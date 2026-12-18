# Reproduction

Use an unmodified extracted directory, Python 3.10 or later, and no optimization flags. Standard library only. Preserve line endings when comparing hashes.

~~~text
python -I reproduce.py check
python -I reproduce.py finite
~~~

The finite run regenerates both CSV files in a new scratch directory, then checks them against the included tables. A second checker refines all centers. To typeset the article, run pdflatex -no-shell-escape -halt-on-error two-families.tex twice from paper with a full LaTeX installation. Further passes may be needed for bookmarks. PDF metadata can vary. To check the optional database comparison, supply a separately obtained [Mossinghoff file](https://raw.githubusercontent.com/mossinghoff/Mahler-Measure-Database/main/AllSmallMeasures_200.txt) with SHA-256 797a2b294bd36403bf5fd814922ec9b3e3f20c24096b2ae1281b416029470b9b. Run python -I experiments/compare.py AllSmallMeasures_200.txt in the package root. The database is unnecessary for the proofs and is not redistributed.

Use Lean 4.36.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9. The nine dependency revisions are pinned in lake-manifest.json. Use an existing cache matching these locks or prepare it in a copy with Lake. Fetching dependencies requires a network connection. Do not update the pinned revisions. A typical setup in a clean copy is the following.

~~~text
lake exe cache get
lake env python -I reproduce.py lean
lake env python -I reproduce.py fresh
~~~

The last command already includes the ordinary checks. With a matching LEAN_PATH and the toolchain on PATH, omit the lake env prefix. The Python driver builds the local sources one at a time with autoImplicit disabled, warnings treated as errors, and a new object directory. It invokes leanchecker for each module and compares the reported axiom sets. Use the driver for the local graph. The Lake project supplies the dependency environment. Large kernel checks can take considerable time. Files in .replay are disposable outputs. SHA256SUMS.txt covers all supplied files except itself.
