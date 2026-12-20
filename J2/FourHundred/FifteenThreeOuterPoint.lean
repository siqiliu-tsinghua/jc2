module

public import J2.FourHundred.FifteenThreeOuterSilent
public import J2.FourHundred.FifteenThreeSplit
public import J2.Residue.SwitchedDelay
import J2.ThreeEightyFour.TwelveSlide
import J2.HundredEight.FourTerminal

/-! # Double points at the ramified split -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

omit [IsAlgClosed K] in
theorem normalized (hp : Starts P 6) (hq : Starts Q 10)
    (h₁ : Bound (inward 11 5) P (-((↑(11:ℕ):ℤ)*↑(6:ℕ))))
    (h₂ : Bound (inward 11 5) Q (-((↑(11:ℕ):ℤ)*↑(10:ℕ))))
    (h₅ : entry P 3 5 = 0) (hj : localJac 15 25 P Q = MvPolynomial.C J*x K^33)
    (hn : J ≠ 0) (hv : Value Q (G*P^2) 10 128 i v) (hi : i ≤ 8 ∨ i = 9 ∧ (border G).eval 0 = 0) : v = 0 := by
  let U := focus 11 5 6 P
  let V := focus 11 5 10 Q
  have hj' : localJac 9 15 U V = MvPolynomial.C (5*J) := by
    have ht := inward_source h₁ h₂ hj
    change localJac 9 15 U V = MvPolynomial.C ((((5:ℕ):ℤ):K)*J)*x K^0 at ht
    simpa using ht
  have s₁ : Outer.Strip U 6 := by simpa using Outer.strip h₁ 1
  have s₂ : Outer.Strip V 10 := by simpa using Outer.strip h₂ 1
  have hx : zoom 11 5 P = x K^66*U := zoom_eq (m:=66) (by simpa using h₁)
  obtain ⟨l,hl,hi',R,hr⟩ : ∃ l, (l = 0 ∨ l = 5) ∧ (i ≤ 8 ∧ l = 0 ∨ i = 9 ∧ l = 5) ∧
      x K^l ∣ zoom 11 5 G := by
    rcases hi with h|⟨h,hg⟩
    · exact ⟨0,.inl rfl,.inl ⟨h,rfl⟩,by simp⟩
    exact ⟨5,.inr rfl,.inr ⟨h,rfl⟩,zoom_at_zero hg (by decide) (by decide)⟩
  have he : zoom 11 5 (G*P^2) = x K^(l+132)*(R*U^2) := by
    rw [map_mul,map_pow,hx,mul_pow,← pow_mul,hr,pow_add]
    ring
  by_contra ne
  have hi'' := hv.zoom_min ne (by decide) (by decide : 0 < 11) (by decide : 0 < 5) h₂
    (show x K^(l+132) ∣ _ from ⟨_,he⟩) (by omega)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le' hi''
  have hw := hv.zoom_to (M:=16) (by decide) (by decide : 0 < 11) (by decide : 0 < 5)
    h₂ he hj.symm (by omega)
  refine ne (Outer.silent s₁ s₂ rfl rfl ?_ ?_ hj' (mul_ne_zero (by norm_num) hn)
    ?_ ?_ (Outer.zoom_gap hl hr) (by unfold Outer.missing Outer.gap; omega) (by omega) hw)
  · unfold U
    rw [h₁.focus_read (q:=0) (by decide) rfl]
    exact MvPolynomial.mem_support_iff.mp hp.mem
  · unfold V
    rw [h₂.focus_read (q:=0) (by decide) rfl]
    exact MvPolynomial.mem_support_iff.mp hq.mem
  · unfold U
    rw [h₁.focus_read (q:=3) (by decide) rfl,h₅]
  · exact hq.column_degree (by decide : 0 < 11) (by decide : 0 < 5) h₂

theorem double_eval (h : Chart P Q 3 5 5 7 2)
    (hv : Value Q (G*P^2) 10 128 i v) (hi : i ≤ 8 ∨ i = 9 ∧ (border G).eval 0 = 0) : v = 0 := by
  obtain ⟨U,V,path,c,t⟩ := h.forced (a:=11) (b:=5) (by decide +kernel) (by decide) rfl
  obtain ⟨J,hn,hj⟩ := c.equation
  obtain ⟨W,hW,hw⟩ := path.switched_weight hv (by decide)
  let a := -entry U 3 5 / ((border U).coeff 6*6)
  let S := subst (x K) (shiftY 3 a)
  have he : entry (S U) 3 5 = 0 := by
    unfold S
    rw [← coeffX_coeff,ThreeEightyFour.Twelve.slide_row U (by decide) a,
      coeff_add,coeff_C_mul,coeff_derivative,coeffX_coeff]
    have hne : (border U).coeff 6 ≠ 0 := by
      rw [border_coeff]
      exact MvPolynomial.mem_support_iff.mp c.first.mem
    unfold a
    norm_num
    field_simp
    ring
  have hb := bound_shiftY (w:=inward 11 5) (n:=3) (by decide) a
  refine normalized (i:=i) (G:=S W) (c.first.shift (Q:=shiftY 3 a) (by simp [shiftY]))
    (c.second.shift (Q:=shiftY 3 a) (by simp [shiftY]))
    (t.first.subst (bound_x _ _) hb) (t.second.subst (bound_x _ _) hb) he ?_ hn ?_ ?_
  · change localJac 15 25 U V = MvPolynomial.C J*x K^33 at hj
    rw [localJac_subst_y,hj,map_mul,subst_C,map_pow,subst_x]
    simp [shiftY,x,y]
  · simpa only [S,map_mul,map_pow] using hw.shift (by decide) (by decide : 0 < 3) a
  · have hb' : border (S W) = border G := by
      unfold S
      rw [border_subst]
      simp [shiftY,hW]
    rwa [hb']

theorem double_zero (h : Chart P Q 3 5 5 7 2)
    (hv : Value Q (G*P^2) 10 128 i v) (hi : i ≤ 8) : v = 0 :=
  double_eval h hv (.inl hi)

abbrev innerP (U : Plane K) := focus 5 4 (3*15) U
abbrev innerQ (V : Plane K) := focus 5 4 (5*15) V

omit [IsAlgClosed K] in
theorem Fourth.order (h : Fourth P Q U V f L) (ht : f.IsRoot t) (hn : t ≠ 0) :
    f.rootMultiplicity t = 2 := by
  have hp := (rootMultiplicity_pos h.sheet.monic.ne_zero).mpr ht
  rw [h.orbit.order hn] at hp ⊢
  have hm := (Opposite.masses_mem L).mpr ⟨_,(GD.root_mem h.orbit.ne).mpr hp,rfl⟩
  simpa [h.masses] using hm

theorem Fourth.select (h : Fourth P Q U V f L) (hj : j ≤ 8)
    (hv : AtIndex (innerQ V) (G*(innerP U)^2) 75 128 j v) :
    Value (center 0 (innerQ V)) (center 0 (G*(innerP U)^2)) 35 128 j v := by
  obtain ⟨a,ha,hw⟩ := h.sheet.sum (by omega) hv
  have hf := h.sheet.monic.ne_zero
  have hz := (rootMultiplicity_pos hf).mp (by rw [h.orbit.order_zero]; decide)
  have hu := hw 0 hz
  rw [h.orbit.order_zero] at hu
  rw [← ha,Finset.sum_eq_single_of_mem 0 ((GD.root_mem hf).mpr
      (by rw [h.orbit.order_zero]; decide))]
  · exact hu
  intro t ht hn
  have hr := (rootMultiplicity_pos hf).mp ((GD.root_mem hf).mp ht)
  have he := h.order hr hn
  have hw' := hw t hr
  rw [he,map_mul,map_pow] at hw'
  exact double_zero (h.sheet.chart t he (by decide)) hw' hj


end J2.FourHundred.FifteenThree
