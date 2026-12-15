module

public import J2.TwoTwentyEight.First
public import J2.Poles.Face
public import J2.Moment.BoxQuotient
public import J2.Poles.Light
public import J2.Poles.PrincipalBound

/-! # The elevenfold branches with light complementary horizontal roots -/

@[expose] public section
noncomputable section
namespace J2.TwoForty
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H T : Plane K} {z : K} {f g W : Polynomial K} {J : K}
open TwoTwentyEight

variable {B : ℕ}

namespace ElevenFace
variable (h : Face 3 4 3 2 B P Q f J) (h₀ : f.rootMultiplicity 0 = 11)
include h h₀

theorem tie : Tie P Q 3 4 11 1 4 := by
  have ht := h.at_zero h₀ (by decide)
  obtain ⟨_,_,path,_,t⟩ := ht.forced (by decide +kernel)
    (by decide : Nat.Coprime 1 4) (by decide)
  obtain ⟨rfl,rfl⟩ := path.trivial ht (by decide)
  exact t

theorem form (hf : f = X^11*g) :
    EndForm 3 4 11 4 (initialCol P 1 4 33) (initialCol Q 1 4 44) (g.eval 0) (4*J) := by
  have hc : center (0:K) = AlgHom.id K (Plane K) := by
    ext i; fin_cases i <;> simp [center]
  have path : Shifts 3 4 2 11 (center 0 P) (center 0 Q) P Q := by rw [hc]; exact .refl
  have ht := (tie h h₀).endForm (h.at_zero h₀ (by decide)) path h.first h.second (n := 19)
    (by rw [hc,AlgHom.id_apply,AlgHom.id_apply]; exact h.equation)
    (g := g) (by simpa using hf) (d := 1) rfl (by decide) rfl
  simpa using ht

theorem stationary (moment : Value P (y K^3*Q) 33 40 4 0) (hf : f = X^11*g)
    (hg : g.eval 0 ≠ 0) : g.coeff 1 = 0 := by
  have ht := tie h h₀
  have hz := next_zero ht.first ht.second h.equation moment (form h h₀ hf) hg
    (mul_ne_zero (by norm_num) h.jn)
  have hp : (coeffX (stretch 33 P) 1).coeff 34 = 0 := by rw [hz,coeff_zero]
  rw [next_row (m := 33) ht.first,
    show 1+33 = 4*0+1*34 from rfl,entry_zoom _ (by decide : 0 < 4),
    entry,← border_coeff,h.first,hf,mul_pow,← pow_mul,coeff_X_pow_mul _ (11*3) 1] at hp
  have hh := congrArg (fun p => (p : Polynomial K).eval 0) (derivative_pow g 3)
  rw [← coeff_zero_eq_eval_zero,coeff_derivative] at hh
  simp [hp] at hh
  have h₁ := hh.resolve_left hg
  rw [← coeff_zero_eq_eval_zero,coeff_derivative] at h₁
  simpa using h₁

theorem impossible (hb : 13 ≤ B) (hb' : B < 30)
    (hl : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 1)
    (moment : Value P (y K^3*Q) 33 40 4 0) : False := by
  obtain ⟨g,hg,hn⟩ := order_factor h.monic.ne_zero 0
  rw [h₀,map_zero,sub_zero] at hg
  have hd := h.degree
  rw [hg,natDegree_mul (pow_ne_zero _ X_ne_zero)
    (show g ≠ 0 from fun he => hn (by rw [he,eval_zero])),natDegree_X_pow] at hd
  obtain ⟨S,hs⟩ := h.clock
  have hv := hs.prime_tail rfl (p := 19) rfl (by decide) (by decide) hg hn
    (by omega) (by omega) hl
  exact hv (stationary h h₀ moment hg hn)

end ElevenFace

structure Wide (B : ℕ) (P Q : Plane K) (f W : Polynomial K) (J : K) : Prop extends
    Principal 3 4 3 2 B 11 9 P Q f W J where
  size : 13 ≤ B
  upper : B < 30
  simple : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 1

namespace Wide
variable (h : Wide B P Q f W J)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem face : Face 3 4 3 2 B P Q f J :=
  ⟨by decide,by decide,by decide,by decide,h.bound,h.monic,h.deg,h.clock,
    h.first,h.second,h.jn,h.equation⟩

theorem tie : Tie P Q 3 4 11 1 4 := ElevenFace.tie h.face h.root

theorem form (hf : f = X^11*g) :
    EndForm 3 4 11 4 (initialCol P 1 4 33) (initialCol Q 1 4 44) (g.eval 0) (4*J) :=
  ElevenFace.form h.face h.root hf

omit [CharZero K] [IsAlgClosed K] in
theorem heavy : (border P).rootMultiplicity 0 = 33 := by
  rw [h.first,order_pow h.monic.ne_zero,h.root]

omit [CharZero K] [IsAlgClosed K] in
theorem light (ht : z ≠ 0) : (border P).rootMultiplicity z ≤ 3 := by
  rw [h.first,order_pow h.monic.ne_zero]
  have := h.simple z ht
  omega

theorem pole : W.coeff 3 ≠ 0 := by
  have hb' := h.size
  obtain ⟨T,R,hb,hu,hv⟩ := h.poly.jet h.pos (by decide : 0 < 40)
  rw [← hv 3 (by decide)]
  obtain ⟨g,hg,hn⟩ := order_factor h.monic.ne_zero 0
  rw [h.root,map_zero,sub_zero] at hg
  have hv := hb.select_zero (show (border T).rootMultiplicity 0 = 33 by rw [hu,h.heavy]) (by decide) (by omega)
    (i := 3) (by decide) h.source (by
      intro z hz _
      rw [hu]
      have := h.light hz
      norm_num
      omega)
  exact Eleven.value_nonzero hv (by decide) h.tie.first h.tie.second (h.form hg)
    hn (mul_ne_zero (by norm_num) h.jn)

theorem third (cap : Bound (axis 0) P 9) : Value P (y K^3*Q) 33 40 4 0 := by
  have hb' := h.size
  have h₁ : Moment.Box P 9 (3*B) := ⟨cap,h.poly.height⟩
  have h₂ : Moment.Box Q 12 (4*B) :=
    ⟨h.right (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) cap,
     h.secondHeight⟩
  obtain ⟨T,R,hb,hu,he⟩ := h₁.cutoff h₂ h.poly.origin (by decide) (d := 3) rfl
    (j := 3) (by omega) (by omega) h.equation (k := 1) (by decide)
    (i := 4) (by decide) (t := 40) (by decide)
  have hv := hb.select_power (show (border T).rootMultiplicity 0 = 33 by rw [hu,h.heavy]) (by decide) (by omega)
    (i := 4) (by decide) (h.source.multiple (y K^3)) (by
      intro z ht _
      rw [hu]
      have := h.light ht
      norm_num
      omega)
  simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply,he] using hv

theorem stationary (cap : Bound (axis 0) P 9) (hf : f = X^11*g)
    (hg : g.eval 0 ≠ 0) : g.coeff 1 = 0 :=
  ElevenFace.stationary h.face h.root (h.third cap) hf hg

theorem impossible (hp : CornerBound (dir 1 (↑(3+1:ℕ))) P 9 (3*B)) : False := by
  obtain ⟨U,V,h',hu⟩ := h.lower h.pole (by decide) hp
  have w := Wide.mk h' h.size h.upper h.simple
  exact ElevenFace.impossible w.face w.root w.size w.upper w.simple (w.third hu)

end Wide

theorem twelfth (h : Branch P Q H z 60 3 4 42 15 3 1 3 2 11)
    (w : Normal P Q 3 4 45 15) : False := by
  obtain ⟨U,V,f,W,J,g,hp,ho⟩ := principal_of_orders h w rfl (n := 9) rfl (.inl (by decide))
  refine Wide.impossible ⟨g,by decide,by decide,?_⟩ hp
  intro t ht
  rw [ho]
  exact h.other_orders (by decide) (by decide +kernel) _ (by simpa using ht)

end J2.TwoForty
