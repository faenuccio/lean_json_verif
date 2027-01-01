/* For the sanitizers only (`lake -R -K cRoutines=true -K sanitize=true build`, `scripts/routines_sanitize.sh`); never in a library
   that is used. Lean allocates its objects with mimalloc, whose blocks AddressSanitizer does not see: a routine reading past the
   end of a byte array of Lean would read the next object, without a report. So here each routine with an array or a string that
   it only reads (borrowed) is called on a copy of it in memory from `malloc`, of exactly its size, which AddressSanitizer
   surrounds with memory that may not be read. The lakefile compiles `routines.c` with each such routine renamed
   (`-Djson_lib_slice=json_lib_slice_unguarded`, ...); the functions below take their names and call them. After the call the copy
   must have one reference again, the one made here: a routine that kept one, or gave one away too many, stops the program. */
#include <lean/lean.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* The copy of a byte array, a string or an array, with its capacity its size. */
static lean_object * copy(b_lean_obj_arg o) {
    size_t head, size, bytes;
    if (lean_is_sarray(o)) {
        head = sizeof(lean_sarray_object); size = lean_sarray_size(o); bytes = size * lean_sarray_elem_size(o);
    } else if (lean_is_string(o)) {
        head = sizeof(lean_string_object); size = lean_string_size(o); bytes = size;
    } else if (lean_is_array(o)) {
        head = sizeof(lean_array_object); size = lean_array_size(o); bytes = size * sizeof(lean_object *);
    } else {
        fprintf(stderr, "guard.c: not an array or a string\n");
        abort();
    }
    lean_object * c = (lean_object *)malloc(head + bytes);
    if (!c) abort();
    memcpy(c, o, head + bytes);
    lean_set_st_header(c, lean_ptr_tag(o), lean_ptr_other(o));
    c->m_cs_sz = 0;
    /* the size, then the capacity, follow the header in the three kinds */
    ((size_t *)((char *)c + sizeof(lean_object)))[1] = size;
    return c;
}

/* After the call: the copy has the one reference made here. */
static void release(lean_object * c, char const * routine) {
    if (c->m_rc != 1) {
        fprintf(stderr, "guard.c: %s left %d references to an argument it borrows, not 1\n", routine, (int)c->m_rc);
        abort();
    }
    free(c);
}

lean_obj_res json_lib_slice_unguarded(b_lean_obj_arg a, size_t i, size_t j);
LEAN_EXPORT lean_obj_res json_lib_slice(b_lean_obj_arg a, size_t i, size_t j) {
    lean_object * c = copy(a);
    lean_obj_res r = json_lib_slice_unguarded(c, i, j);
    release(c, "json_lib_slice");
    return r;
}

lean_obj_res json_lib_extract_unguarded(b_lean_obj_arg a, b_lean_obj_arg i, b_lean_obj_arg j);
LEAN_EXPORT lean_obj_res json_lib_extract(b_lean_obj_arg a, b_lean_obj_arg i, b_lean_obj_arg j) {
    lean_object * c = copy(a);
    lean_obj_res r = json_lib_extract_unguarded(c, i, j);
    release(c, "json_lib_extract");
    return r;
}

lean_obj_res json_lib_of_bytes_unguarded(b_lean_obj_arg b);
LEAN_EXPORT lean_obj_res json_lib_of_bytes(b_lean_obj_arg b) {
    lean_object * c = copy(b);
    lean_obj_res r = json_lib_of_bytes_unguarded(c);
    release(c, "json_lib_of_bytes");
    return r;
}

lean_obj_res json_lib_of_bytes_at_unguarded(uint8_t want, b_lean_obj_arg b);
LEAN_EXPORT lean_obj_res json_lib_of_bytes_at(uint8_t want, b_lean_obj_arg b) {
    lean_object * c = copy(b);
    lean_obj_res r = json_lib_of_bytes_at_unguarded(want, c);
    release(c, "json_lib_of_bytes_at");
    return r;
}

uint8_t json_lib_equal_from_unguarded(b_lean_obj_arg a, size_t i, b_lean_obj_arg s, b_lean_obj_arg jo);
LEAN_EXPORT uint8_t json_lib_equal_from(b_lean_obj_arg a, size_t i, b_lean_obj_arg s, b_lean_obj_arg jo) {
    lean_object * c = copy(a), * d = copy(s);
    uint8_t r = json_lib_equal_from_unguarded(c, i, d, jo);
    release(c, "json_lib_equal_from");
    release(d, "json_lib_equal_from");
    return r;
}

lean_obj_res json_lib_unsure_object_unguarded(b_lean_obj_arg a, b_lean_obj_arg t, b_lean_obj_arg po);
LEAN_EXPORT lean_obj_res json_lib_unsure_object(b_lean_obj_arg a, b_lean_obj_arg t, b_lean_obj_arg po) {
    lean_object * c = copy(a), * d = copy(t);
    lean_obj_res r = json_lib_unsure_object_unguarded(c, d, po);
    release(c, "json_lib_unsure_object");
    release(d, "json_lib_unsure_object");
    return r;
}

lean_obj_res json_lib_push_string_unguarded(uint8_t ascii, lean_obj_arg out, b_lean_obj_arg s);
LEAN_EXPORT lean_obj_res json_lib_push_string(uint8_t ascii, lean_obj_arg out, b_lean_obj_arg s) {
    lean_object * d = copy(s);
    lean_obj_res r = json_lib_push_string_unguarded(ascii, out, d);
    release(d, "json_lib_push_string");
    return r;
}

lean_obj_res json_lib_scalar_end_unguarded(b_lean_obj_arg values, b_lean_obj_arg no, b_lean_obj_arg io);
LEAN_EXPORT lean_obj_res json_lib_scalar_end(b_lean_obj_arg values, b_lean_obj_arg no, b_lean_obj_arg io) {
    lean_object * c = copy(values);
    lean_obj_res r = json_lib_scalar_end_unguarded(c, no, io);
    release(c, "json_lib_scalar_end");
    return r;
}

lean_obj_res json_lib_push_run_unguarded(uint8_t ascii, uint8_t isObject, b_lean_obj_arg names,
        b_lean_obj_arg values, b_lean_obj_arg io, b_lean_obj_arg jo, lean_obj_arg out);
LEAN_EXPORT lean_obj_res json_lib_push_run(uint8_t ascii, uint8_t isObject, b_lean_obj_arg names,
        b_lean_obj_arg values, b_lean_obj_arg io, b_lean_obj_arg jo, lean_obj_arg out) {
    lean_object * n = copy(names), * v = copy(values);
    lean_obj_res r = json_lib_push_run_unguarded(ascii, isObject, n, v, io, jo, out);
    release(n, "json_lib_push_run");
    release(v, "json_lib_push_run");
    return r;
}

double json_lib_float_at_unguarded(b_lean_obj_arg high, b_lean_obj_arg low, b_lean_obj_arg a, size_t i, size_t e);
LEAN_EXPORT double json_lib_float_at(b_lean_obj_arg high, b_lean_obj_arg low, b_lean_obj_arg a, size_t i, size_t e) {
    lean_object * h = copy(high), * l = copy(low), * c = copy(a);
    double r = json_lib_float_at_unguarded(h, l, c, i, e);
    release(h, "json_lib_float_at");
    release(l, "json_lib_float_at");
    release(c, "json_lib_float_at");
    return r;
}

double json_lib_float_of_unguarded(b_lean_obj_arg high, b_lean_obj_arg low, uint8_t neg, b_lean_obj_arg c, b_lean_obj_arg x);
LEAN_EXPORT double json_lib_float_of(b_lean_obj_arg high, b_lean_obj_arg low, uint8_t neg, b_lean_obj_arg c, b_lean_obj_arg x) {
    lean_object * h = copy(high), * l = copy(low);
    double r = json_lib_float_of_unguarded(h, l, neg, c, x);
    release(h, "json_lib_float_of");
    release(l, "json_lib_float_of");
    return r;
}

lean_obj_res json_lib_string_end_unguarded(b_lean_obj_arg a, size_t i, uint8_t esc);
LEAN_EXPORT lean_obj_res json_lib_string_end(b_lean_obj_arg a, size_t i, uint8_t esc) {
    lean_object * c = copy(a);
    lean_obj_res r = json_lib_string_end_unguarded(c, i, esc);
    release(c, "json_lib_string_end");
    return r;
}

lean_obj_res json_lib_string_end_at_unguarded(uint8_t want, b_lean_obj_arg a, size_t i, uint8_t esc);
LEAN_EXPORT lean_obj_res json_lib_string_end_at(uint8_t want, b_lean_obj_arg a, size_t i, uint8_t esc) {
    lean_object * c = copy(a);
    lean_obj_res r = json_lib_string_end_at_unguarded(want, c, i, esc);
    release(c, "json_lib_string_end_at");
    return r;
}

lean_obj_res json_lib_index_text_unguarded(b_lean_obj_arg a);
LEAN_EXPORT lean_obj_res json_lib_index_text(b_lean_obj_arg a) {
    lean_object * c = copy(a);
    lean_obj_res r = json_lib_index_text_unguarded(c);
    release(c, "json_lib_index_text");
    return r;
}

lean_obj_res json_lib_index_text_at_unguarded(uint8_t want, b_lean_obj_arg a);
LEAN_EXPORT lean_obj_res json_lib_index_text_at(uint8_t want, b_lean_obj_arg a) {
    lean_object * c = copy(a);
    lean_obj_res r = json_lib_index_text_at_unguarded(want, c);
    release(c, "json_lib_index_text_at");
    return r;
}
