module

public import J2.FourHundred.FifteenThreeFourth
public import J2.FourHundred.FifteenThreeRemaining

/-! # Cancellation of the seventh moment at the four double points -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

namespace Fourth

omit [CharZero K] [IsAlgClosed K] in
theorem expand (h : Fourth P Q U V f L) (p : ℕ)
    (hG : zoom 5 4 G = x K^l*H) :
    zoom 5 4 (y K^p*G*U^2) =
      x K^(5*p+l+450)*(y K^p*H*(innerP U)^2) := by
  have hx : zoom 5 4 U = x K^225*innerP U := zoom_eq (m:=225) (by simpa using h.tie.first)
  have hy : zoom 5 4 (y K) = x K^5*y K := subst_y _ _
  rw [map_mul,map_mul,map_pow,hy,hG,map_pow,hx,pow_add,pow_add,mul_pow,mul_pow,
    ← pow_mul,← pow_mul]
  ring

set_option maxRecDepth 4096 in
theorem lower (h : Fourth P Q U V f L) (hp : p ≤ 10) (hl : l ≤ 1)
    (ht : i ≤ 31 ∨ p ≤ 7)
    (hv : Value V (y K^p*G*U^2) 75 512 i v)
    (hg : x K^(4*l) ∣ zoom 5 4 G) (hn : v ≠ 0) : 106+7*p+5*l ≤ 5*i := by
  obtain ⟨W,hW⟩ := hg
  have he := h.expand p hW
  have hi := hv.zoom_min hn (by decide) h.tie.ap h.tie.bp h.tie.second
    (show x K^(5*p+4*l+450) ∣ _ from ⟨_,he⟩) (by omega)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le' hi
  by_cases hlt : j ≤ 8
  · have hv' := h.select hlt (hv.zoom_to (by decide) h.tie.ap h.tie.bp h.tie.second
      he hj.symm (by omega))
    simp [center] at hv'
    have hc := h.sheet.chart 0 h.orbit.order_zero (by decide)
    simp [center] at hc
    have := tip_min hc hv' hn (by omega)
    omega
  omega

theorem exact_two (h : Fourth P Q U V f L)
    (hv : Value V (y K^2*U^2) 75 512 24 0) : False := by
  have hg := h.expand 2 (l:=0) (G:=1) (H:=1) (by simp)
  rw [mul_one] at hg
  have hw := h.select (j:=6) (by decide)
    (hv.zoom_to (by decide) h.tie.ap h.tie.bp h.tie.second hg rfl (by decide))
  have hc := h.sheet.chart 0 h.orbit.order_zero (by decide)
  simp at hc
  apply tip_2 hc
  simpa [center] using hw

end Fourth

theorem Fourth.major (h : Fourth (center z P) (center z Q) U V f L)
    (hn : ¬Value V (y K^7*U^2) 75 512 31 0) :
    ∃ α : K[X], α.eval 0 = z ∧ Major P Q z (moveY α) := by
  obtain ⟨u,hu,hu',hv'⟩ := Axis.path_move h.path
  have he : translateY u (moveY u) = y K := by simp [translateY,moveY,subst_along]
  refine ⟨u,hu,?_,?_,?_⟩
  · intro p i G v hp hi hv hn'
    have hw := move hv hu (by decide)
    rw [hu',hv',map_mul,map_pow,he] at hw
    exact h.lower hp (l:=0) (by decide) (.inl hi) hw (by simp) hn'
  · intro p i G v hp hg hv hn'
    have hw := move hv hu (by decide)
    rw [hu',hv',map_mul,map_pow,he] at hw
    have hG : (border (translateY u G)).eval 0 = 0 := by
      rw [translateY,border_subst,map_add,border_y,border_along,hu]
      simpa using hg
    exact h.lower (by omega) (l:=1) (by decide) (.inr hp) hw
      (zoom_at_zero hG (by decide) (by decide)) hn'
  · intro p i hp hv
    have hw := move hv hu (by decide)
    rw [hu',hv',map_pow,he] at hw
    rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h.exact_two hw
    · exact hn hw

variable {M : ℕ → K[X]}

theorem Pair.cancel_seven (h : Pair P Q f z J)
    (hm : Minors.Table Q (P^2) B 100 512 5 M)
    (hc : RationalMinors.Cap 100 300 4 20 512 5 M)
    (u : Fourth (center z P) (center z Q) U V g L) :
    Value V (y K^7*U^2) 75 512 31 0 := by
  by_contra hn
  obtain ⟨α,ha,hs⟩ := u.major hn
  obtain ⟨β,hb,hr⟩ := h.minor
  obtain ⟨c,ht⟩ := h.moments (moveY α) (moveY β)
  have e : Test α β c := ⟨ha.trans_ne h.nz,hb,P,Q,B,M,ht,hm,hc⟩
  exact e.impossible (prices h hs hr ht (by simp [moveY,border_along,ha])
    (by simp [moveY,border_along,hb]))

omit [CharZero K] [IsAlgClosed K] in
theorem Fourth.balance (h : Fourth P Q U V f L)
    (hv : Value V (y K^7*U^2) 75 512 31 0) :
    AtIndex (innerQ V) (y K^7*(innerP U)^2) 75 128 9 0 := by
  have he := h.expand 7 (l:=0) (G:=1) (H:=1) (by simp)
  rw [mul_one] at he
  exact hv.zoom_to (by decide) h.tie.ap h.tie.bp h.tie.second he rfl (by decide)


end J2.FourHundred.FifteenThree
