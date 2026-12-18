module

public import J2.Eight351.Choose
public import J2.Eight351.Data1
public import J2.Eight351.Data7
public import J2.Eight351.Data8
public import J2.TripleClock.Labels

/-! # No residual signed clock with three heavy sites and equal labeled values -/

@[expose] public section
noncomputable section
namespace J2.Eight351
open Polynomial
open scoped Classical

namespace Cert
open Eightfold.Mother TripleClock

variable {K : Type*} [Field K] {σ : ℕ → K}
  {M R F G : K[X]} {z w d : K} {m n j k : ℕ}


variable [CharP K 19] {i l r s v t y u a : K}

theorem excluded (hh : Match z w i l M) (hs : Shape M R) (hd : d ≠ 0)
    (he : clockOp (cubic z w) M R = C d) : False := by
  obtain ⟨j,hj,hk,ht⟩ := labels hh.first hh.other
  obtain ⟨r,s,h⟩ := ratios hh (regular hd he)
  rw [ht] at h
  obtain ⟨t,y,u,v,Z,W,S,a,F,G,g⟩ : ∃ (t y u v Z W S a : K) (F G : K[X]), Chart t y u v Z W S a j F G := by
    by_cases h₀ : 1-r-6*(s/j) = 0
    · rw [show cubic z w = cubic w z by unfold cubic; ring] at he
      exact normalized he hd hs hk (flipped h) (flip_den h hk h₀)
    exact normalized he hd hs hk h h₀
  rcases hj with rfl | rfl | rfl
  · exact g.impossible valid1
  · exact g.impossible valid7
  exact g.impossible valid8

theorem three (hi : label i) (hl : label l) (ht : label t)
    (hs : Shape M R) (hd : d ≠ 0)
    (he : clockOp ((X-C z)*(X-C w)*(X-C u)) M R = C d)
    (hp : factor i z w u M = factor l w u z M)
    (hq : factor l w u z M = factor t u z w M) : False := by
  have hc {z w u i l : K} (hi : label i) (hl : label l)
      (he : clockOp ((X-C z)*(X-C w)*(X-C u)) M R = C d)
      (hp : factor i z w u M = factor i w u z M)
      (hq : factor i w u z M = factor l u z w M) : False := by
    have hv := change_variable he (Y := X+C u) (b := 1) (by simp)
    have hf : ((X-C z)*(X-C w)*(X-C u)).comp (X+C u) = cubic (z-u) (w-u) := by
      simp only [mul_comp,sub_comp,C_comp,X_comp,cubic,map_sub]
      ring
    rw [hf,mul_one] at hv
    apply excluded (match_of_labels hi hl hp hq) _ hd hv
    simpa only [Shape,natDegree_comp,natDegree_X_add_C,mul_one] using hs
  rcases repeated hi hl ht with rfl|rfl|rfl
  · exact hc hi ht he hp hq
  · apply hc hl hi _ hq (hp.trans hq).symm
    convert he using 2
    ring
  apply hc ht hl _ (hp.trans hq).symm hp
  convert he using 2
  ring

end Cert

end J2.Eight351
