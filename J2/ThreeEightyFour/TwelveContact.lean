module

public import J2.ThreeEightyFour.TwelveFlat
public import J2.ThreeEightyFour.TwelveMirror
import J2.GD.Flux.Transport
import J2.Approx.DoubleTerm

/-! # Control of the next odd row at each triple root -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem symmetry {P Q : K[X]} (he : EndForm 2 3 3 2 P Q a J) :
    P.comp (-X) = P ∧ Q.comp (-X) = -Q := by
  have hp : P.comp (-X) = P := by
    ext i
    rw [show (-X : K[X]) = C (-1)*X by simp,comp_C_mul_X_coeff]
    by_cases hi : i ≤ 6
    · by_cases hh : 2 ∣ 6-i
      · interval_cases i <;> norm_num <;> exact absurd hh (by decide)
      rw [show P.coeff i = 0 from he.first i hi hh]
      simp
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_eq_of_lt (show P.natDegree = 6 from he.da)
      (not_le.mp hi))]
    simp
  have hq : Q.comp (-X) = -Q := by
    ext i
    rw [show (-X : K[X]) = C (-1)*X by simp,comp_C_mul_X_coeff,coeff_neg]
    by_cases hi : i ≤ 9
    · by_cases hh : 2 ∣ 9-i
      · interval_cases i <;> norm_num <;> exact absurd hh (by decide)
      rw [show Q.coeff i = 0 from he.second i hi hh]
      simp
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_eq_of_lt (show Q.natDegree = 9 from he.db)
      (not_le.mp hi))]
    simp
  exact ⟨hp,hq⟩

omit [IsAlgClosed K] in
theorem terminal (t : Tie P Q 2 3 3 1 1)
    (hj : localJac 8 12 P Q = MvPolynomial.C J*x K^14) (hn : J ≠ 0)
    (he : EndForm 2 3 3 1 (initialCol P 1 1 6) (initialCol Q 1 1 9) a J)
    (h₅ : entry P 1 5 = 0) : Terminal (focus 1 1 6 P) (focus 1 1 9 Q) J := by
  have hp : (initialCol P 1 1 6).coeff 5 = 0 := (t.first.initial_entry t.bp
    (i := 1) rfl).trans h₅
  obtain ⟨h₁,h₂⟩ := symmetry (Small360.parity he hn hp)
  refine ⟨hn,he.da,?_,h₁,h₂⟩
  have hs := inward_source t.first t.second hj
  norm_num [focus] at hs ⊢
  exact hs

omit [IsAlgClosed K] [CharZero K] in
theorem read_focus (h : zoom 1 1 P = x K^6*U)
    (he : n+j = 6+i) : entry U i j = entry P n j := by
  have hr := entry_zoom 1 (by decide : 0 < 1) P n j
  rw [one_mul,one_mul,he,h,← coeffX_coeff,coeffX_pad,coeffX_coeff] at hr
  exact hr

omit [IsAlgClosed K] [CharZero K] in
theorem high (h : zoom 1 1 P = x K^6*U) (ho : OddGap P n)
    (hi : i+1 < n) (hj : 5 ≤ j) (he : (i+j)%2 = 1) : entry U i j = 0 := by
  by_cases hk : j ≤ 6+i
  · rw [read_focus h (n := 6+i-j) (by omega),← coeffX_coeff,ho _ (by omega) (by omega),coeff_zero]
  have hd := zoom_degree P (6+i)
  rw [h,coeffX_pad] at hd
  rw [← coeffX_coeff,coeff_eq_zero_of_natDegree_lt (by omega)]

omit [IsAlgClosed K] in
theorem deep (h : Terminal U V J) (hp : zoom 1 1 P = x K^6*U)
    (ht : Bound (inward 1 1) P (-6)) (ho : OddGap P n)
    (hn : n%2 = 1) (hl : 2 ≤ n) : ∀ j < 5, entry P n j = 0 := by
  have hm := h.through (n := n-1) (by omega)
    (fun i _ hi j hj he => high hp ho (by omega) hj he)
  intro j hj
  by_cases hh : n+j < 6
  · exact under (a := 1) (b := 1) (k := 6) ht (by omega)
  have hv := coeffX_vanish hm.1 (show n+j-6 < n-1 by omega)
  have hw := congrArg (fun A : K[X] => A.coeff j) hv
  have hi : Odd (n+j-6+j) := Nat.odd_iff.mpr (by omega)
  rw [coeffX_sub,coeff_sub,coeffX_coeff,coeffX_coeff,mirror_entry,hi.neg_one_pow,coeff_zero] at hw
  rw [← read_focus hp (i := n+j-6) (by omega)]
  apply mul_left_cancel₀ (show (2:K) ≠ 0 by norm_num)
  linear_combination hw

theorem Column.deep (h : Column P Q f J) (hz : z ∈ group f 3) (ho : OddGap P n)
    (hn : n%2 = 1) (hl : 2 ≤ n) : (X-C z)^5 ∣ coeffX P n := by
  obtain ⟨t,_,he⟩ := h.angle hz
  have hp : OddGap (center z P) n := by
    intro i hi hi'
    rw [coeffX_center,ho i hi hi',zero_comp]
  have hw : entry (center z P) 1 5 = 0 := by
    rw [← coeffX_coeff,hp 1 hl rfl,coeff_zero]
  have ht := terminal t (h.toFace.centered z) h.jn he hw
  apply order_of_center
  exact Twelve.deep ht (zoom_eq t.first) t.first hp hn hl

theorem Column.third (h : Column P Q f J) (a : Attached P Q)
    (ho : coeffX P 1 = 0) (hg : coeffX Q 1 = 0) :
    2*coeffX Q 3 = 3*f*coeffX P 3 ∧
    ∃ R : K[X], R.natDegree ≤ 4 ∧ Flow 3 f (coeffX P 3) R := by
  have hp : OddGap P 3 := by intro i hi hi'; rwa [show i = 1 by omega]
  have hq : OddGap Q 3 := by intro i hi hi'; rwa [show i = 1 by omega]
  have hm := h.flat (.inr rfl) hp (fun z hz => h.deep hz hp rfl (by decide))
  obtain ⟨ht,R,hd,hr⟩ := reduce h (a.lift h) hp hq rfl (by decide) (a.bound 3) hm
  have := hr.degree h.degree (a.bound 3)
  exact ⟨ht,R,by omega,hr⟩

end J2.ThreeEightyFour.Twelve
