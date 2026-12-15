module

public import J2.OddAngle.Column
public import J2.Poles.NestedWeight
public import J2.Poles.NestedSplit
public import J2.Poles.SingleMoment

/-! # The two required coefficients at the elevenfold child -/

@[expose] public section
noncomputable section
namespace J2.OddAngle
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R H : Plane K}
    {f : K[X]} {J z v : K} {k : ℕ}
variable {d i : ℕ}

structure Inner (P Q : Plane K) (f : K[X]) (J : K) : Prop extends Face 2 3 6 3 14 P Q f J where
  root : f.rootMultiplicity 0 = 11
  other : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 1

theorem Inner.only (h : Inner P Q f J) (hi : i ≤ 7)
    (ht : AtIndex P (y K^d*Q) 28 128 i 0) :
    Value P (y K^d*Q) 22 128 i 0 := by
  obtain ⟨B,R,hw,he⟩ := ht
  have hb := hw.border_of_degree (by decide) (h.monic.pow 2) (by rw [natDegree_pow,h.degree])
    one_ne_zero (by rw [map_one,one_mul,h.first])
  have hh : (border B).rootMultiplicity 0 = 22 := by rw [hb,order_pow h.monic.ne_zero,h.root]
  have hp := hw.select_power hh (by decide) (by decide) (by omega : i+2*(2*6) < 128)
    (h.source.multiple _) (by
      intro t ht _
      rw [hb,order_pow h.monic.ne_zero]
      have := h.other t ht
      interval_cases i <;> constructor <;> omega)
  simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply,he] using hp

theorem Inner.probe (h : Inner P Q f J) (hd : d = 0 ∨ d = 2) (hi : 2*i = 12+d)
    (ht : AtIndex P (y K^d*Q) 28 128 i 0) : False := by
  have hv := h.only (by omega) ht
  have hc := h.at_zero h.root (by decide)
  obtain ⟨U,V,path,_,t⟩ := hc.forced (a := 1) (b := 2) (by decide +kernel) (by decide) rfl
  obtain ⟨hu,hv'⟩ := path.trivial hc (by decide)
  subst U V
  obtain ⟨F,hF,_⟩ := order_factor h.monic.ne_zero 0
  rw [h.root] at hF
  have hs : Shifts 2 3 3 11 (center 0 P) (center 0 Q) P Q := by
    simpa [center] using (Shifts.refl (r := 2) (s := 3) (c := 3) (k := 11) (P := P) (Q := Q))
  have form := t.endForm hc hs h.first h.second (h.centered 0) hF (d := 1) rfl (by decide) rfl
  have hy := MomentLead.y K 1 2
  have hlead : MomentLead 1 2 d (y K^d) := by
    simpa only [mul_one] using (show MomentLead 1 2 (d*1) (y K^d) from
      ⟨hy.1.inward_power d,by rw [hy.1.initial_power,hy.2,pow_one,mul_one]⟩)
  obtain ⟨hb,hb'⟩ := hlead.1.initial_mul t.second
  obtain ⟨R,hR,hz,hdiv⟩ := hv.leading (by decide) t.ap t.bp t.first hb
    (by omega) (by omega) form.da
  rw [hb',hlead.2] at hdiv
  rw [zero_mul] at hz
  have hn : (↑(2:ℕ):K)*J/↑(1:ℕ) ≠ 0 := by norm_num [h.jn]
  rcases hd with rfl|rfl
  · rw [pow_zero,one_mul] at hdiv
    exact first form hn (by decide) (by decide) (by decide) hR hdiv hz
  have ha : initialCol P 1 2 22 ≠ 0 := by
    intro e
    have hd : (initialCol P 1 2 22).natDegree = 22 := form.da
    rw [e,natDegree_zero] at hd
    contradiction
  have hq := degree_mod_lt (initialCol Q 1 2 33) ha
  rw [degree_eq_natDegree ha,show (initialCol P 1 2 22).natDegree = 22 from form.da] at hq
  exact second form hn (by decide) (by decide) (by decide) hq
    ⟨initialCol Q 1 2 33 / initialCol P 1 2 22,by linear_combination -(EuclideanDomain.mod_add_div (initialCol Q 1 2 33)
      (initialCol P 1 2 22))⟩ hR hdiv hz

open TwoTen.Nine (square)

theorem fourteen (h : Face 2 3 20 4 20 P Q f J) (hz : f.rootMultiplicity z = 14)
    (hv : Value (center z P) (center z Q) 28 256 21 v) :
    v ≠ 0 ∧ ((∀ a : K, Value (center z P) (center z (square z a*Q)) 28 256 24 0) →
      False) := by
  let A := fun U V : Plane K => ∃ f J, Inner U V f J
  have t : Nested (center z P) (center z Q) 28 42 A :=
    single_nested (h.chart hz (by decide)) (by decide +kernel) (d := 6) (e := 3) (j := 11)
      (by decide +kernel) (fun hf h₀ hs _ _ => ⟨_,_,hf,h₀,hs⟩)
  constructor
  · intro he
    apply t.nonzero (j := 6) (N := 128) _ (he ▸ hv) (by decide) rfl (by decide)
    rintro U V ⟨_,_,g⟩ h
    exact g.probe (d := 0) (i := 6) (.inl rfl) rfl (by simpa)
  intro hh
  apply t.moment (j := 7) (M := 128) (i := 24) (N := 256) (d := 2) _ _ (by decide) rfl (by decide)
  · rintro U V ⟨_,_,g⟩ h
    exact g.probe (.inr rfl) rfl h
  intro a
  simpa [center,square] using hh a

theorem fourteen_column (h : Branch P Q H z 100 2 3 80 20 5 1 20 4 14) : False :=
  column h (by decide) (by decide) (by decide +kernel) fourteen

end J2.OddAngle
