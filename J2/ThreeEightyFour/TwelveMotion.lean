module

public import J2.ThreeEightyFour.TwelveTangent
import J2.Poles.NestedSplit
import J2.Small360.Angle

/-! # First odd motion of a terminal triple root -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

variable {R : K[X]}

abbrev moved (P : Plane K) (z : K) (n : ℕ) (a : K) :=
  subst (x K) (shiftY n a) (center z P)

omit [CharZero K] [IsAlgClosed K] in
theorem move_center (P : Plane K) (z : K) (n : ℕ) (a : K) :
    center z (subst (x K) (shiftY n a) P) = moved P z n a := by
  simp only [moved,center,shiftY,subst_subst,subst_x,subst_y,map_add,map_mul,subst_C,map_pow,
    add_right_comm]

omit [IsAlgClosed K] [CharZero K] in
theorem high_motion (h : zoom 1 1 P = x K^6*U) (ho : OddGap P n)
    (ht : entry P n 5 = 0) (hi : i ≤ n) (hj : 5 ≤ j) (he : (i+j)%2 = 1)
    (hl : i < n ∨ 6 < j) : entry U i j = 0 := by
  by_cases hk : j ≤ 6+i
  · by_cases hs : 6+i-j = n
    · have : j = 5 := by omega
      subst j
      exact (read_focus h (n := n) (by omega)).trans ht
    rw [read_focus h (n := 6+i-j) (by omega),← coeffX_coeff,ho _ (by omega) (by omega),coeff_zero]
  have hd := zoom_degree P (6+i)
  rw [h,coeffX_pad] at hd
  rw [← coeffX_coeff,coeff_eq_zero_of_natDegree_lt (by omega)]

structure Motion (P Q : Plane K) (n : ℕ) (a v : K) : Prop where
  tie : Tie P Q 2 3 3 1 1
  degree : (initialCol P 1 1 6).natDegree = 6
  amp : Amplitude (initialCol P 1 1 6) (initialCol Q 1 1 9) v
  nz : v ≠ 0
  eqs : ∀ U V, U = focus 1 1 6 P → V = focus 1 1 9 Q →
    Matches U V n ∧ coeffX (U-mirror U) n = dilate 2 n a (border U) ∧
      coeffX (V+mirror V) n = dilate 3 n a (border V)

omit [IsAlgClosed K] in
theorem motion (t : Tie P Q 2 3 3 1 1)
    (hj : localJac 8 12 P Q = MvPolynomial.C J*x K^14) (hJ : J ≠ 0)
    (ha : a ≠ 0) (he : EndForm 2 3 3 1 (initialCol P 1 1 6) (initialCol Q 1 1 9) a J)
    (hn : n%2 = 1) (ho : OddGap P n) (ht : entry P n 5 = 0)
    (hl : (6-n:K)*entry P n 6 = (6*(6-n:K)-8)*a^2*b) :
    ∃ v, Motion P Q n (-b/(6-n:K)) v := by
  have hh : entry P 1 5 = 0 := by
    by_cases hn' : n = 1
    · rwa [← hn']
    rw [← coeffX_coeff,ho 1 (by omega) rfl,coeff_zero]
  have h := terminal t hj hJ he hh
  obtain ⟨v,hv⟩ := Small360.amp_exists (he.da.symm ▸ (by decide : 0 < 2*3)) (initialCol Q 1 1 9)
    (A := initialCol P 1 1 6)
  refine ⟨v,t,he.da,hv,?_,?_⟩
  · have hw := Small360.triple_law he ha hJ (.inl rfl) hv
    rintro rfl
    simp [hJ] at hw
  rintro U V rfl rfl
  have hp : zoom 1 1 P = x K^6*focus 1 1 6 P := zoom_eq t.first
  have hm := h.through (n := n) (by omega) (fun _ _ hi _ hj hs =>
    high_motion hp ho ht hi.le hj hs (.inl hi))
  refine ⟨hm,h.tangent hm hn (fun _ hj hs =>
    high_motion hp ho ht le_rfl (by omega) hs (.inr hj)) ?_⟩
  rw [read_focus hp (n := n) (by omega),show (border (focus 1 1 6 P)).coeff 6 = a^2 from he.leadA]
  have hu := six_unit (K := K) hn
  field_simp
  linear_combination hl

theorem Column.moves (h : Column P Q f J) (hz : z ∈ group f 3)
    (hn : n%2 = 1) (ho : OddGap P n) (hr : Flow n f (coeffX P n) R) :
    ∃ v, Motion (moved P z n (-R.eval z)) (moved Q z n (-R.eval z)) n
      (-(derivative R).eval z/(6-n:K)) v := by
  have hn' : 0 < n := by omega
  have hs := h.toFace.shear (-R.eval z) hn'
  obtain ⟨t,ha,he⟩ := angle_of_face hs hz
  have hj := hs.centered z
  rw [move_center,move_center] at t hj
  rw [lower,upper,move_center,move_center] at he
  obtain ⟨L,hl,_⟩ := order_factor h.monic.ne_zero z
  rw [(mem_group (by decide : 0 < 3)).mp hz] at hl
  obtain ⟨S,hs,hv⟩ := hr.triple h.first hl hn'
  obtain ⟨ht,hw⟩ := read_slide hs hn
  exact motion t hj h.jn ha he hn (slide_gap ho hn' _ _) (ht 5 (by decide)) (hw.trans hv)

end J2.ThreeEightyFour.Twelve
