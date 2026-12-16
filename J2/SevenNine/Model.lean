module

public import J2.SevenNine.Bracket

/-! # The bounded seven-to-nine pair with its possible odd remainders -/

@[expose] public section
noncomputable section
namespace J2.SevenNine
open MvPolynomial Residue Light

variable {K : Type*} [Field K] {P Q U V H T B R S A D W L : Plane K}
    {z J a b c d e v s : K} {f g u G : Polynomial K} {i j k m n r : ℕ} {δ : Light.Duo K}

def Limit (n : ℕ) (u : Polynomial K) (P : Plane K) : Prop :=
  ∃ A B, Bound ordinary (pair A B) (↑(6*n:ℕ)) ∧ rise u A = x K^(6*n)*P

structure Model (P Q R : Plane K) (u G : Polynomial K) (s J : K) : Prop where
  ph : Bound (dir 2 1) P 7
  qh : Bound (dir 2 1) Q 9
  rh : Bound (dir 2 1) R 2
  pm : slice P 7 = 1
  qm : slice Q 9 = 1
  un : u.eval 0 ≠ 0
  ud : u.natDegree ≤ 5
  gd : G.natDegree ≤ 3
  jn : J ≠ 0
  original : G = 0 → Limit 7 u P ∧ Limit 9 u Q
  source : Source P Q (C s) R u G J

theorem Tight.extract (h : Tight δ n P) (hm : MonicY P (2*n)) (hd : u.natDegree ≤ 5)
    (hs : Light.Good δ 1 (sqY u)) :
    ∃ A B F H, P = pair A B ∧ rise u A = x K^(6*n)*F ∧ rise u B = x K^(6*n)*H ∧
      Bound (dir 2 1) F n ∧ Bound (dir 2 1) H ((n:ℤ)-7) ∧ slice F n = 1 := by
  obtain ⟨A,B,rfl,⟨F,hF⟩,⟨H,hH⟩⟩ := h.packed hs hm
  obtain ⟨ha,hb⟩ := pair_bounds h.upper
  refine ⟨A,B,F,H,rfl,hF,hH,?_,?_,rise_top hm hF⟩
  · rw [← sub_zero (26*(n:ℤ))] at ha
    intro d hd'
    have := rise_bound ha hd hF d hd'
    rw [wt_dir] at this ⊢
    omega
  intro d hd'
  have := rise_bound hb hd hH d hd'
  rw [wt_dir] at this ⊢
  omega

theorem const_of_zero (hp : Bound (dir 2 1) P 0) : ∃ c, P = C c := by
  refine ⟨P.coeff 0,?_⟩
  ext d
  rw [coeff_C]
  split
  · simp_all
  by_contra hh
  have ht := hp d (mem_support_iff.mpr hh)
  rw [wt_dir] at ht
  have e : d = idx 0 0 := exp_ext (by simp; omega) (by simp; omega)
  have : d = 0 := e.trans (exp_ext (by simp) (by simp))
  grind

theorem Centered.model [CharZero K] [IsAlgClosed K] (h : Centered P Q δ G J) :
    ∃ U V W u s, Model U V W u G s (-J) := by
  obtain ⟨u,hd,hn,hs⟩ := h.left.short h.hp h.zero
  obtain ⟨A,B,U,S,hp,hA,hB,hu,hS,hU⟩ := h.left.extract h.hp hd hs
  obtain ⟨D,E,V,R,hq,hD,hE,hv,hR,hV⟩ := h.right.extract h.hq hd hs
  obtain ⟨s,rfl⟩ := const_of_zero hS
  subst P Q
  refine ⟨U,V,R,u,s,hu,hv,hR,hU,hV,hn,hd,h.degree,neg_ne_zero.mpr h.jn,?_,
    transform hA hB hD hE h.equation⟩
  intro he
  exact ⟨⟨A,B,(h.original he).1,hA⟩,D,E,(h.original he).2,hD⟩

end J2.SevenNine
