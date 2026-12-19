module

public import J2.ThreeEightyFour.HalfIntegral
public import J2.TwoTwentyEight.SevenVariation
public import J2.Cover.Full
public import J2.Path.SingleOrbit
public import J2.Poles.Forced

/-! # The full column and its quadratic ramification at the 23-fold root -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Half
open Polynomial GD Residue Poles TwoTwentyEight

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R G : Plane K} {J z u v : K} {H A B f g s : K[X]} {i j k : ℕ}

structure Column (P Q R : Plane K) (H : K[X]) (J : K) : Prop
    extends Data 2 3 12 3 28 5 P Q R H J where
  root : H.rootMultiplicity 0 = 23
  light : ∀ z : K, z ≠ 0 → H.rootMultiplicity z ≤ 3

omit [CharZero K] [IsAlgClosed K] in
theorem Column.mark (h : Column P Q R H J) : Mark H :=
  ⟨h.degree,h.root,h.light,h.clock⟩

theorem column (h : Branch P Q G z 128 2 3 100 28 4 1 12 3 23) :
    ∃ U V W H J, Column (K := K) U V W H J := by
  obtain ⟨U,V,W,L,g,_,_⟩ := Cover.full h (γ := 5) rfl rfl
  obtain ⟨hz,hl⟩ := h.single_orbit (l := 4) (by decide) (by decide +kernel)
  refine ⟨_,_,_,_,_,g.translate (z^4),?_,?_⟩
  · rw [order_comp g.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),
      eval_add,eval_X,eval_C,zero_add,hz]
  intro t ht
  rw [order_comp g.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),
    eval_add,eval_X,eval_C]
  obtain ⟨S,hS⟩ := g.clock
  have := hS.no_resonance (t+z^4)
  have := hl (t+z^4) (by simpa)
  omega

structure Site (P Q : Plane K) (f g s : K[X]) (u J : K) : Prop where
  p : Bound (inward 1 2) P (-46)
  q : Bound (inward 1 2) Q (-69)
  equation : localJac 24 36 P Q = MvPolynomial.C J*x K^57
  jn : J ≠ 0
  term : Terminal 2 3 23 2 57 (border (expandAt 46 P)) (border (expandAt 69 Q)) f g u (2*J)
  jet : Jet 1 2 16 f s

theorem Column.site (h : Column P Q R H J) :
    ∃ f g s, Site P Q f g s (H.coeff 23) J := by
  have ht := h.toFace.at_zero h.root (by decide)
  obtain ⟨U,W,path,_,t⟩ := ht.forced (by decide +kernel)
    (by decide : Nat.Coprime 1 2) (by decide)
  obtain ⟨hu,hw⟩ := path.trivial ht (by decide)
  subst U W
  obtain ⟨V,hv,_⟩ := order_factor h.monic.ne_zero 0
  rw [h.root,map_zero,sub_zero] at hv
  have hc : center (0:K) = AlgHom.id K (Plane K) := by
    ext i; fin_cases i <;> simp [center]
  have path' : Shifts 2 3 3 23 (center 0 P) (center 0 Q) P Q := by rw [hc]; exact .refl
  have he := t.endForm ht path' h.first h.second (n := 57)
    (by rw [hc,AlgHom.id_apply,AlgHom.id_apply]; exact h.equation)
    (g := V) (by simpa using hv) (d := 1) rfl (by decide) rfl
  have hd : EndForm 2 3 23 2 (border (expandAt 46 P)) (border (expandAt 69 Q))
      (H.coeff 23) (2*J) := by
    rw [hv,show 23 = 0+23 by rfl,coeff_X_pow_mul,coeff_zero_eq_eval_zero]
    simpa [initialCol,expandAt] using he
  obtain ⟨f,g,hh⟩ := hd.compress (q := 57) (mul_ne_zero (by norm_num) h.jn)
    (by decide) (by decide) (by decide) rfl
  obtain ⟨s,hs,_⟩ := jet_truncate (f := f) 1 (by decide : 0 < 2) (by decide : 0 < 16)
    (by rw [← coeff_zero_eq_eval_zero,hh.small.base])
  exact ⟨f,g,s,t.first,t.second,h.equation,h.jn,hh,hs⟩

end J2.ThreeEightyFour.Half
