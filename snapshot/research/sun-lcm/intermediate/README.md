# Lengths 33 to 49

Read EXTENSION.md or Section 12 in the manuscript. These are finite checks used in a proof for every sum at these lengths. Run in this directory with Python 3.10 or later and g++ supporting C++17 and unsigned 128-bit integers. Keep assertions enabled.

~~~sh
python3 verify.py
g++ -std=c++17 -O3 direct.cpp -o /tmp/sun-direct
/tmp/sun-direct
~~~

The first command compiles and runs the divisor profiles and the signed-offset four-site check and verifies all schedules. The second implementation checks the terminal property directly by sums with at most two units of movement. Both find exactly 477,540 initial misses, all of which are repaired. The text uses the stronger two-unit bound, although four would suffice. The separate script witnesses.py can be run to construct examples.
