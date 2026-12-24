/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import CongruentCylinders.CertH3_4
public import CongruentCylinders.CertH9_10
public import CongruentCylinders.CertH1
public import CongruentCylinders.CertH11_10
public import CongruentCylinders.CertH5_4

/-!
# Main certified density upper bounds for freely rotating finite 3D circular cylinders
-/

@[expose] public section

namespace CongruentCylinders

open scoped ENNReal

theorem upper_bound_h3_4
    (hshell : BisectorShellNonpos ((3 : ℝ) / 4) (evalMonoList coeffs_h3_4)) :
    deltaCong ((3 : ℝ) / 4) ≤ (960232252 : ℝ≥0∞) / 1000000000 :=
  CertH3_4.bound hshell

theorem upper_bound_h9_10
    (hshell : BisectorShellNonpos ((9 : ℝ) / 10) (evalMonoList coeffs_h9_10)) :
    deltaCong ((9 : ℝ) / 10) ≤ (943955507 : ℝ≥0∞) / 1000000000 :=
  CertH9_10.bound hshell

theorem upper_bound_h1
    (hshell : BisectorShellNonpos (1 : ℝ) (evalMonoList coeffs_h1)) :
    deltaCong (1 : ℝ) ≤ (946125014 : ℝ≥0∞) / 1000000000 :=
  CertH1.bound hshell

theorem upper_bound_h11_10
    (hshell : BisectorShellNonpos ((11 : ℝ) / 10) (evalMonoList coeffs_h11_10)) :
    deltaCong ((11 : ℝ) / 10) ≤ (953202547 : ℝ≥0∞) / 1000000000 :=
  CertH11_10.bound hshell

theorem upper_bound_h5_4
    (hshell : BisectorShellNonpos ((5 : ℝ) / 4) (evalMonoList coeffs_h5_4)) :
    deltaCong ((5 : ℝ) / 4) ≤ (971719681 : ℝ≥0∞) / 1000000000 :=
  CertH5_4.bound hshell

end CongruentCylinders
