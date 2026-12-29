# Exact short-length replay

Read [proof.md](proof.md) for the argument and attribution. Run the following commands in a clean copy of this directory with Python 3.10 or newer and assertions enabled.

~~~sh
sha256sum --check SHA256SUMS
sh run.sh
~~~

The program uses only the Python standard library and replaces verify.log. It checks complete arithmetic progressions and the two direct short prefixes needed here. The output is an ordinary computer-assisted proof with the mathematical reduction in proof.md.
