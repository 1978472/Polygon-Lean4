# Axiom audit

Lean 4.24.0 on Windows x86-64. All 96 named theorems in the 24 source modules were queried with #print axioms. Every result was exactly [propext, Classical.choice, Quot.sound]. This includes Polygon.main_inequality, Polygon.optimal_range, Polygon.counterexamples, Polygon.simple_attains and Polygon.smooth_realization. The clean build reported the same set. No placeholder, user axiom, native_decide or unsafe proof construction was used.

Audit.lean is an explicit inventory. audit.py scans the project sources, checks the inventory and key names, runs the build, then rejects extra dependencies or incomplete output. This source scan supplements kernel checking. It is not a general hostile-code verifier.

Replay.lean reads the project module data without importing it into the baseline, imports upstream dependencies with trust level zero and calls Lean.Environment.replay. The run supplied 352 constants from 24 modules. All three headline theorems were absent in the baseline and present after replay. The replay API skips unsafe and partial declarations. It uses the same Lean kernel implementation. No independent implementation was used.
