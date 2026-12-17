# Draft: blog post about this project

Notes for a later post, which will probably take the place of the root README. The post itself will be **very concise**: one or two
sentences for each point below, and one chart. The details are here only to choose from. Figures are preliminary until the final
measurements, and the references marked (check) have not been read in the original yet.

---

# For security replace your tried and tested parser with this new one written in the language for maths!?!

## Parsing JSON is hard to get right

JSON looks trivial, and yet it is difficult to parse and write it correctly for every use and to be fast as well.

* Nicolas Seriot, [Parsing JSON is a Minefield](https://seriot.ch/security/parsing_json.html) (2016, updated 2018): more than 300 test
  files, and "there were no two parsers that exhibited the same behaviour". Crashes on deep nesting (100,000 times `[`) and on
  invalid UTF-8, trailing commas accepted, `NaN` accepted, valid numbers refused.
* Parsers that disagree are a security hole:
  * [CVE-2017-12635](https://nvd.nist.gov/vuln/detail/CVE-2017-12635), Apache CouchDB: two parsers in one program took different
    members of `{"roles": …, "roles": …}`, so anyone could become administrator. **The best single example for the post.**
  * Bishop Fox (2021), [JSON interoperability vulnerabilities](https://bishopfox.com/blog/json-interoperability-vulnerabilities):
    the same kind of problem looked for in 49 parsers (check).
* Memory errors, which a safe language alone would prevent (check):
  [CVE-2015-8863](https://nvd.nist.gov/vuln/detail/CVE-2015-8863) in jq, from a long number;
  [CVE-2022-24795](https://osv.dev/vulnerability/CVE-2022-24795) in yajl, from a large input. Not JSON, but well known:
  [Cloudbleed](https://blog.cloudflare.com/incident-report-on-memory-leak-caused-by-cloudflare-parser-bug/) (2017), a bug in an HTML
  parser that leaked private data of other sites.
* Wrong without a crash: several fast libraries round numbers without saying so. In our tests RapidJSON and serde_json, with their
  default settings, did not return the nearest 64-bit float for about a quarter of decimals with 17 digits.

## A test case for an approach

A complete library, small enough to finish and used everywhere: specification, parser, writer and typed data in Lean, with proofs,
and later verified assembly for the inner loops.

## Three questions

1. **Are the specs a complete description of what the software does?**
2. **Are the specs correct?**
3. **Are the specs proven?**

Each can fail in a way that is not easy to see. Examples from this project:

| Question | What went wrong, or could |
|---|---|
| Complete? | *Time.* The parser was proved correct, and took quadratic time to refuse a text with an error near its end: 4.6 s for 100,000 brackets. No theorem spoke of time. |
| Complete? | *Memory.* In the logic memory is unlimited. `1e1000000000` has 12 characters, and as an integer it needs about 400 MB. |
| Complete? | *What is not stated is not verified.* Comparison of numbers was wrong (`0 < 0.001` was false), next to a verified parser. |
| Correct? | *Ambiguity.* "The RFC leaves it open" had been formalised as "anything goes". A parser could then satisfy every theorem and read `{"role":"user","\uDC00ole":"admin"}` as `{"role":"admin"}`. |
| Correct? | *The RFC itself.* Verified erratum 5318 would forbid an unescaped `/` in strings, against the RFC's own example. We do not follow it, and say why. |
| Proven? | *The program that runs is not the one in the proof.* With `@[implemented_by]` a "proved" parser can return 666 for every text, and `#print axioms` shows nothing. The library does not use it. |
| Proven? | *An axiom that is nearly right.* Still needed: a small example, for instance a wrong model of one processor instruction, from which something false follows. |

And one for the other side: a proof found that line numbers would overflow after 2^64 − 1 line ends. 1.4 million test texts had not.

## Should you really replace your tools with this?

Replace a tried and tested pipeline and the standard languages of the industry? Probably not yet. But very soon this might truly be the
most secure option.

* Against: young, few users, and Lean is not yet a usual language for production.
* For: what it does is stated exactly, and the statements are checked by machine at every change.

## What we did

* **The specification**, from RFC 8259, improved again and again. Ways to be certain that it is right:
  * each rule of the RFC with our rule and its meaning beside it, in one text;
  * a proof that its grammar is the one of the RFC, copied literally;
  * a table of every statement of the RFC, and where it is formalised or why not;
  * the JSONTestSuite as theorems, and comparison with independent programs;
  * reviews that tried to satisfy the specification with a dangerous parser. One succeeded, see above.
* **The library**: every text has one meaning, the parser accepts exactly the JSON texts, what is written is read back, errors are at the
  right place.
* **The bugs on the way**: the first attempt at a proof found one in Lean's own library, which wrote `0.00000000000` as `0.e-1`, not
  JSON. It is corrected since.
* **What proofs do not cover is tested**: time that grows too fast, memory, reading from files and pipes.

## Performance

**One chart**: speed after each step, as lines, with the fastest libraries as horizontal references. First pure Lean, then with
assembly. Reading and using all values, and writing; perhaps a second small one for memory.

* The proofs make it safe to optimise hard: the plain function stays the definition, and a theorem says that the fast one is equal.
* At the start of the performance work, yyjson (C) was about 6.5 times as fast as ours at reading into a tree and using every value,
  and 10 times at writing (averages over 23 inputs). Lean's own library took about twice as long as ours.
* Some steps, MB/s: writing typed decimals 7 → 85; `twitter.json` 715 → 972; one tree written by 8 threads 383 → 3993.
* To be fair: many fast libraries put work off or round numbers, so compare only after every value has been used.

## How much did a human read?

In order to know that everything is solid. The honest number, not the size of the proofs (about 30,000 lines for the library, which
nobody has to read):

* the 671 lines in which the guarantees are stated (`ChallengeSpec.lean`, `ChallengeLib.lean`), and the definitions that they use;
* the specification, beside the RFC.

*To fill in: what was really read, by whom, and how the code and the proofs were written.*

## What can be done better?

* **RFCs shared in the form of Lean**, so that all users have the same interpretation. Even better, formalised from the start, so that
  they are certain to be complete.
* **Lean as an ecosystem for production software?** Versions, libraries, exchange of code as with npm or crates.io. One example: a
  package cannot have dependencies only for its proofs, so ours are in a package of their own.
* **Are there gaps in this verification?** What is still trusted: Lean's kernel, its compiler and runtime, the functions of the runtime
  for arrays and large numbers, floating-point arithmetic, the operating system; with assembly also the model of the processor. Time and
  memory are tested, not proved.

---

## Before publishing

* Final measurements on a quiet machine, and the chart.
* Read the references marked (check). Look for an incident with a number or a writer, not only parsers.
* Related work, in one sentence: the JSON library of Dafny, EverParse, Narcissus.
* An example for the axiom that is nearly right.
