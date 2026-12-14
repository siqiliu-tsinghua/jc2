module

public import J2.Eleven.Column
public import J2.Poles.ResidueCap
public import J2.Poles.CappedMoment
public import J2.Residue.Select
public import J2.Path.SingleOrbit
public import J2.Cover.Full

/-! # The direct elevenfold column and its third moment at heights divisible by three -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyEight
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R H : Plane K}
    {f g : Polynomial K} {J z : K}

structure Full (P Q R : Plane K) (f : Polynomial K) (J : K) (p : ℕ := 4) : Prop extends
    Poles.Data 3 4 3 2 (p*3+3) 4 P Q R f J where
  lower : 4 ≤ p
  root : f.rootMultiplicity 0 = 11
  simple : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 1

namespace Full

variable {p : ℕ}

theorem input {M d : ℕ} (h : Branch P Q H z d 3 4 M (p*3+3) 3 1 3 2 11)
    (hp : 4 ≤ p) (he : 3+1*d = (p*3+3)*4)
    (hc : ((Sieve.Edge.mk M (p*3+3) 3 1 3 2 11).corners 3 4).all (fun t =>
      decide (t.2.sum < 11+11) && t.2.all fun i => decide (i ≤ 1 ∨ i = 11)) = true) :
    ∃ U V W : Plane K, ∃ F : Polynomial K, ∃ j : K, Full U V W F j p := by
  obtain ⟨hz,hl⟩ := h.single_orbit (l := 1) (by decide) hc
  obtain ⟨_,_,_,_,g,_,_⟩ := Cover.full h (γ := 4) rfl he
  refine ⟨_,_,_,_,_,g.translate (z^3),hp,?_,?_⟩
  · rw [order_comp g.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),
      eval_add,eval_X,eval_C,zero_add,hz]
  intro t ht
  rw [order_comp g.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),
    eval_add,eval_X,eval_C]
  exact hl _ (by simpa using ht)

variable (h : Full P Q R f J p)
include h

theorem tie : Tie P Q 3 4 11 1 4 := by
  have ht := h.at_zero h.root (by decide)
  obtain ⟨_,_,path,_,t⟩ := ht.forced (by decide +kernel)
    (by decide : Nat.Coprime 1 4) (by decide)
  obtain ⟨rfl,rfl⟩ := path.trivial ht (by decide)
  exact t

theorem form (hf : f = X^11*g) :
    EndForm 3 4 11 4 (initialCol P 1 4 33) (initialCol Q 1 4 44) (g.eval 0) (4*J) := by
  have hc : center (0:K) = AlgHom.id K (Plane K) := by
    ext i; fin_cases i <;> simp [center]
  have path : Shifts 3 4 2 11 (center 0 P) (center 0 Q) P Q := by rw [hc]; exact .refl
  have ht := h.tie.endForm (h.at_zero h.root (by decide)) path h.first h.second (n := 19)
    (by rw [hc,AlgHom.id_apply,AlgHom.id_apply]; exact h.equation)
    (g := g) (by simpa using hf) (d := 1) rfl (by decide) rfl
  simpa using ht

omit [CharZero K] [IsAlgClosed K] in
theorem heavy : (border P).rootMultiplicity 0 = 33 := by
  rw [h.first,order_pow h.monic.ne_zero,h.root]

omit [CharZero K] [IsAlgClosed K] in
theorem light (ht : z ≠ 0) : (border P).rootMultiplicity z ≤ 3 := by
  rw [h.first,order_pow h.monic.ne_zero]
  have := h.simple z ht
  omega

theorem pole : entry R 3 (3*(p*3+3)-1) ≠ 0 := by
  have hmin := h.lower
  obtain ⟨g,hg,hn⟩ := order_factor h.monic.ne_zero 0
  rw [h.root,map_zero,sub_zero] at hg
  have hv := (h.table.forward 40).select_zero h.heavy (by decide) (by omega)
    (i := 3) (by decide) h.source (by
      intro z hz _
      have := h.light hz
      norm_num
      omega)
  exact Eleven.value_nonzero hv (by decide) h.tie.first h.tie.second (h.form hg)
    hn (mul_ne_zero (by norm_num) h.jn)

theorem capped : ∃ U V W, Full U V W f J p ∧ Bound (axis 0) U 9 ∧ Bound (axis 0) V 12 := by
  have hz := h.root
  have hmin := h.lower
  obtain ⟨U,V,W,h',hp,hq⟩ := h.bounds_of_residue (p := p) (z := 0) (by decide)
    (by decide) (by decide) hmin rfl (by omega) (by omega) h.pole
  exact ⟨U,V,W,⟨h',hmin,hz,h.simple⟩,hp,hq⟩

theorem third (cap : Bound (axis 0) P 9) : Value P (y K^3*Q) 33 40 4 0 := by
  have hz := h.root
  have hmin := h.lower
  have ho := (h.outer_orders (z := 0) (by decide) (by decide) (by omega)
    (by omega) (by omega)).2
  obtain ⟨S,hs⟩ := table h.table.monic (by omega) (by decide : 0 < 4) h.table.first
    (n := 3+4*(p*3+3)) (Q := y K^3*Q) (by
      rw [Nat.cast_add,add_mul]
      exact ((bound_y K _).pow 3).mul h.table.second)
  have he := ho.capped_moment cap (t := p+1) (by omega) h.table h.source
    (by decide) (G := 36*p+27) (by omega) (H := 48*p+36) (by omega)
    (by decide) (by decide) (by omega) hs (by omega) (i := 4) (by decide)
  have hv := (hs.forward 40).select_power h.heavy (by decide) (by omega)
    (i := 4) (by decide) (h.source.multiple (y K^3)) (by
      intro z ht _
      have := h.light ht
      norm_num
      omega)
  simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply,he] using hv

end Full

end J2.TwoTwentyEight
