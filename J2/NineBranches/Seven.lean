module

public import J2.NineBranches.Certificate
public import J2.TwoHundred.Seven.Read
public import J2.GD.JetNonzero
public import J2.Poles.SingleMoment
public import J2.Residue.ChildDelay
public import J2.Residue.RootSum

/-! # The weighted cubic root coefficient at the zero child of mass seven -/

@[expose] public section
noncomputable section
namespace J2.NineBranches
open Polynomial Poles Residue Cluster

open TwoHundred.Seven.Cert

theorem test : GD.JetNonzero 29 4 3 7 9 1 3 :=
  GD.JetNonzero.of_test (by decide) (by decide) (by decide) (by decide)
    (fun F hf hd => ⟨point F,value_label hf hd⟩) rfl rfl four_test Certificate.unit_test
    Certificate.exclude

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G R : Plane K} {z w v J : K} {f : K[X]} {i : ℕ}

theorem seven_pole {A B W : K[X]} {u : K}
    (h : EndForm 3 4 7 3 A B u J) (hn : J ≠ 0)
    (hd : W.degree < 21) (hr : W.coeff 20 = 0) (ht : A ∣ X*B-W) : False := by
  obtain ⟨f,g,hh⟩ := h.compress hn (by decide) (by decide) (by decide) (q := 16) rfl
  obtain ⟨l,hl,hl'⟩ := GD.jet_truncate 1 hh.rp (by decide : 0 < 3+1) hh.jet.base
  have hv := hh.jet_nonzero (m := 7) (n := 9) (by decide) (by decide) rfl (by decide)
    (by decide) (by decide : Nat.Prime 29) (by decide) (by decide) (by decide) hl hl' test
  exact hv (hh.missing (p := 1) (j := 1) (d := 3) (w := 1) (by decide) (by decide)
    (by decide) rfl rfl hd hr (by simpa using ht) hl)

open scoped Classical in
theorem seven (h : Face 3 4 3 5 9 P Q f J) (hz : f.rootMultiplicity 0 = 7)
    (hs : ∀ t, t ≠ 0 → f.rootMultiplicity t ≤ 1)
    (hv : AtIndex P (y K*Q) 27 128 3 0) : False := by
  obtain ⟨u,hu,hw⟩ := hv.root_sum (r := 3) (m := 9) (c := 1) (by simpa using h.first)
    one_ne_zero h.monic h.degree (by decide) (by decide) (by decide)
  have hh := (rootMultiplicity_pos h.monic.ne_zero).mp (show 0 < f.rootMultiplicity 0 by omega)
  have ht := hw 0 hh
  rw [Finset.sum_eq_single_of_mem 0 ((GD.root_mem h.monic.ne_zero).mpr (by omega))] at hu
  · rw [hz,hu] at ht
    have hp : Value P (y K*Q) 21 128 3 0 := by simpa [center] using ht
    have hc := h.at_zero hz (by decide)
    obtain ⟨U,V,path,_,t⟩ := hc.forced (a := 1) (b := 3) (by decide +kernel) (by decide) rfl
    obtain ⟨hu,hv⟩ := path.trivial hc (by decide)
    subst U V
    obtain ⟨F,hF,_⟩ := order_factor h.monic.ne_zero 0
    rw [hz] at hF
    have ht : Shifts 3 4 5 7 (center 0 P) (center 0 Q) P Q := by
      simp only [center,map_zero,add_zero,subst_id]
      exact .refl
    have form := t.endForm hc ht h.first h.second (h.centered 0) hF (d := 2) rfl (by decide) rfl
    have hy := MomentLead.y K 1 3
    obtain ⟨hb,hb'⟩ := hy.1.initial_mul t.second
    obtain ⟨T,hT,hr,hdiv⟩ := hp.leading (by decide) t.ap t.bp t.first hb rfl (by decide) form.da
    rw [hb',hy.2,pow_one] at hdiv
    exact seven_pole form (by norm_num [h.jn]) hT (hr.trans (zero_mul _)) hdiv
  intro t ht hn
  have he := (GD.root_mem h.monic.ne_zero).mp ht
  have h₁ := hw t ((rootMultiplicity_pos h.monic.ne_zero).mp he)
  have ho : f.rootMultiplicity t = 1 := by have := hs t hn; omega
  rw [ho] at h₁
  exact (h.chart ho (by decide)).delay (a := 8) (b := 3) (i := 3) (N := 128)
    (by decide +kernel) (by decide) rfl (by decide) (by decide) _ _ h₁

end J2.NineBranches
