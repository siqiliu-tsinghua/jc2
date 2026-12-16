module

public import J2.FiveRows.Prepare

/-! # Both orbit patterns give the same three polynomial identities and seven moment bounds -/

@[expose] public section
noncomputable section
namespace J2.FiveRows
open Polynomial Residue Poles Cluster Fold FoldPlane Sixteen

variable {K : Type*} [Field K]
    {P Q H U V G W R T E : Plane K} {z w v J : K} {f L : K[X]} {i j q : ℕ}
    {b : K} {a d e k n m N : ℕ}

open FiveTable

structure Raw (P Q W : Plane K) (f : K[X]) (b J : K) : Prop
    extends FoldPlane.Source P Q W J, Sparse P Q W where
  bn : b ≠ 0
  jn : J ≠ 0
  base : f.coeff 0 = b^4
  deg : f.natDegree = 3
  first : border P = f^2
  second : border Q = f^3
  small : Width P 8
  large : Width Q 12
  third : Width W 18
  sixth : tab W 6 6 = 0
  moments : ∀ n, 0 < n → n ≤ 7 → ∃ S, RootMoment (tab P) S b n
  p_all : ∀ k m, tab P k m ≠ 0 → m ≤ 6*k ∧ 5*k ≤ 32+m
  q_all : ∀ k m, tab Q k m ≠ 0 → m ≤ 6*k ∧ 5*k ≤ 48+m
  w_all : ∀ k m, tab W k m ≠ 0 → 5*k ≤ 72+m

theorem cube [CharZero K] (h : FoldPlane.Source P Q W J) (hp : border P = f^2)
    (hb : f.coeff 0 = b^4) (hq : tab Q 0 0 = b^12) (hn : b ≠ 0) : border Q = f^3 := by
  have ht := congrArg border h.relation
  have he : (border Q)^2 = (f^3)^2 := by
    simp only [defect,map_sub,map_pow,map_mul,diag,border_x,zero_pow (by decide : 6 ≠ 0),
      zero_mul,mul_zero,hp,sub_eq_zero,← pow_mul] at ht
    rw [← pow_mul]
    exact ht
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (border Q+f^3)*(border Q-f^3) = 0 by
    rw [← sq_sub_sq,he,sub_self])).resolve_left
  intro hh
  have hc := congrArg (fun g : K[X] => g.eval 0) hh
  simp only [eval_add,eval_pow,eval_zero,← coeff_zero_eq_eval_zero,hb,tab_border,hq,
    ← pow_mul] at hc
  exact mul_ne_zero (by norm_num : (2:K) ≠ 0) (pow_ne_zero 12 hn)
    (by rw [two_mul]; exact hc)

variable [CharZero K] [IsAlgClosed K]

theorem raw (h : Fifth P Q R H f L J b) (hl : Level (dir 1 1) P 40) :
    ∃ U V W, Raw U V W (seed (-b) L) (-b) J ∧ ∀ k, tab U k 1 = read 32 P k 1 := by
  have hh : Frame P Q (-b) J := frame (by simpa only [neg_neg] using h) hl
  obtain ⟨u,B,hr⟩ := hh.normalize
  let A := P-MvPolynomial.C u*x K^40
  let D := MvPolynomial.C J⁻¹*defect A B
  have hc : Companion A B D (-b) J := hr.companion
  have ht : Agree 40 A P := by
    rw [Agree,show A-P = -(MvPolynomial.C u*x K^40) by unfold A; ring,dvd_neg]
    exact dvd_mul_left _ _
  obtain ⟨U,hu,hw⟩ := tab_fold (a := 32) (d := 8) hc.left
  obtain ⟨V,hv,hv'⟩ := tab_fold (a := 48) (d := 12) hc.right
  obtain ⟨W,he,he'⟩ := tab_third hc
  have hb := seed_base (seed_row h).1 (-b)
  have hd := seed_degree hh.bn h.orbits.nz (seed_row h).2.1
  have hp : border U = seed (-b) L^2 := by
    ext k
    rw [tab_border,hu,translated_seed h ht]
  have ha : read 32 A 6 0 ≠ 0 := by
    rw [← hu,← tab_border,hp]
    have hg := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt
      (show 0 < (seed (-b) L^2).natDegree by rw [natDegree_pow,hd]; decide))
    rw [leadingCoeff,natDegree_pow,hd] at hg
    exact hg
  have hs := to_source hc rfl hu hv he ha
  have hq : tab V 0 0 = (-b)^12 := by
    rw [hv,(show At 48 0 0 0 48 by constructor <;> decide).read_eq,TwoTwentyFive.Full.base hc.q]
  refine ⟨U,V,W,⟨hs,sparse hu hv he hc.eighth,hh.bn,hh.jn,hb,hd,hp,
    cube hs hp hb hq hh.bn,hw,hv',he',?_,?_,?_,?_,?_⟩,?_⟩
  · rw [he]; exact hc.twelfth
  · rw [hu]; exact fun _ => root_moment h hl ht hc.low
  · rw [hu]
    intro k m hn
    have := of_read hn
    unfold At at this
    omega
  · rw [hv]
    intro k m hn
    have := of_read hn
    unfold At at this
    omega
  · rw [he]
    intro k m hn
    unfold companion Fold.drop at hn
    have := of_read hn
    unfold At at this
    omega
  intro k
  rw [hu]
  by_cases hk : k ≤ 6
  · exact translate_read ht hk _
  unfold Fold.read
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]

end J2.FiveRows
