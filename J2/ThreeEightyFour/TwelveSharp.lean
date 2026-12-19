module

public import J2.ThreeEightyFour.TwelveLight
public import J2.ThreeEightyFour.TwelveClock

/-! # Sharper bounds on the third and seventh variations -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

omit [IsAlgClosed K] [CharZero K] in
theorem unscale (ha : a ≠ 0) (ho : OddGap (MvPolynomial.C a*P) n) : OddGap P n := by
  intro i hi hi'
  have he := ho i hi hi'
  rw [coeffX_scale] at he
  exact (mul_eq_zero.mp he).resolve_left (C_ne_zero.mpr ha)

omit [IsAlgClosed K] in
theorem top_odd (h : Symmetric f) (hi : i % 2 = 1) : f.coeff i = 0 := by
  have he := congrArg (fun A : K[X] => A.coeff i) h
  rw [show (-X : K[X]) = C (-1)*X by simp,comp_C_mul_X_coeff,
    (show Odd i from Nat.odd_iff.mpr hi).neg_one_pow] at he
  linear_combination -he/2

theorem Attached.sharp (h : Attached P Q) (ho : OddGap P 3) :
    (coeffX P 3).natDegree ≤ 25 ∧ (coeffX P 7).natDegree ≤ 30 := by
  have ht := h.bound
  obtain ⟨U,V,f,J,z,a,b,g,hl,_,hz,h₀,t,ha,_,rfl,rfl⟩ := h.parent
  have hp : zoom 1 1 (center z U) = x K^24*focus 1 1 24 (center z U) := zoom_eq t.first
  have hn : z ≠ 0 := by rintro rfl; omega
  have hu := unscale ha ho
  obtain ⟨hw,he⟩ := midpoint g hz h₀ hp (hu 1 (by decide) rfl)
  obtain ⟨p,l⟩ := get_arc g hw
  obtain ⟨q,r⟩ := get_arc (z := z) (w := -z) g (by simpa using h₀)
  have hf := (pair_first hn he t.first hp hu (degree_at hl z 1) l r).1
  have hs := (short_odd hn he).1
  constructor
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    by_cases hd : 27 < j
    · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (ht 3) hd)
    rw [coeffX_scale,coeff_C_mul]
    rcases show j = 26 ∨ j = 27 by omega with rfl | rfl
    · rw [← read_parent hp (i := 1) rfl]
      have hx := congrArg (fun A : K[X] => A.coeff 26) hf
      rw [show (-X : K[X]) = C (-1)*X by simp,comp_C_mul_X_coeff,coeff_neg] at hx
      norm_num at hx
      linear_combination a*hx/2
    · rw [← read_parent hp (i := 0) rfl,coeffX_zero,top_odd hs rfl,mul_zero]
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    by_cases hd : 31 < j
    · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (ht 7) hd)
    rw [show j = 31 by omega,coeffX_scale,coeff_C_mul,← read_parent hp (i := 0) rfl,
      coeffX_zero,top_odd hs rfl,mul_zero]

theorem Column.sharp_third (h : Column P Q f J) (a : Attached P Q)
    (hp : OddGap P 3) (hq : OddGap Q 3) :
    2*coeffX Q 3 = 3*f*coeffX P 3 ∧
    ∃ R : K[X], R.natDegree ≤ 2 ∧ Flow 3 f (coeffX P 3) R := by
  obtain ⟨ht,R,hd,hr⟩ := h.third a (hp 1 (by decide) rfl) (hq 1 (by decide) rfl)
  have := hr.degree h.degree (i := 1) (a.sharp hp).1
  exact ⟨ht,R,by omega,hr⟩

theorem Column.four (h : Column P Q f J) (hc : (group f 3).card = 4) :
    f = nodes (group f 3)^3 ∧ ∃ R : K[X], ∃ c : K, Model 4 (nodes (group f 3)) 1 R c := by
  obtain ⟨L,R,c,hf,hm⟩ := h.model
  rw [hc] at hm
  have hd := hm.dl
  have hl : L.natDegree = 0 := by omega
  have he : L = 1 := by rw [eq_C_of_natDegree_eq_zero hl,← hl,hm.lm.coeff_natDegree,map_one]
  rw [he,mul_one] at hf
  rw [he] at hm
  exact ⟨hf,R,c,hm⟩

theorem Column.later (h : Column P Q f J) (a : Attached P Q) (hc : (group f 3).card = 4)
    (hn : n = 5 ∨ n = 7) (hp : OddGap P n) (hq : OddGap Q n) :
    2*coeffX Q n = 3*f*coeffX P n ∧
    ∃ R : K[X], R.natDegree ≤ 7 ∧ Flow n f (coeffX P n) R := by
  have hm : Flat f (coeffX P n) := by
    intro z
    by_cases hz : z ∈ group f 3
    · rw [(mem_group (by decide : 0 < 3)).mp hz]
      exact h.deep hz hp (by omega) (by omega)
    rw [(h.four hc).1,order_pow (nodes_monic _).ne_zero,nodes_order]
    simp [hz]
  obtain ⟨ht,R,hd,hr⟩ := reduce h (a.lift h) hp hq (by omega) (by omega) (a.bound n) hm
  refine ⟨ht,R,?_,hr⟩
  rcases hn with rfl | rfl
  · omega
  have := hr.degree h.degree (i := 6) (a.sharp (hp.before (by decide))).2
  omega

end J2.ThreeEightyFour.Twelve
