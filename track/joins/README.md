# Second checks of selected joins

Each named module here was compiled successfully, then checked with leanchecker -v followed by that module name. These replays check the module's new declarations using the compiled imports. They are separate from rebuilding every dependency or replaying the whole library with --fresh. The .sha256 files give the input hashes relative to the directory containing each source. Each .time file records elapsed seconds and peak resident memory in KiB. The .log files contain the checker output.
