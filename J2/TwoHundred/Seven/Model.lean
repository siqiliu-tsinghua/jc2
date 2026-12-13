module

public import J2.TwoHundred.Seven.Light

/-! # A single univariate system for all diagonal splitting patterns -/

@[expose] public section
noncomputable section
namespace J2.TwoHundred.Seven
open Polynomial

variable {K : Type*} [Field K] {f g p q t u : Polynomial K} {d c b κ : K}

structure Model (f g p q t u : Polynomial K) (d c b κ : K) : Prop extends
    Layers f g p q t u κ where
  test : Constraints f p t d c b
  f0 : f.coeff 0 ≠ 0
  g0 : g.coeff 0 ≠ 0
  df : f.natDegree = 7
  dg : g.natDegree = 9
  dp : p.natDegree ≤ 6
  dq : q.natDegree ≤ 9
  dt : t.natDegree ≤ 6
  du : u.natDegree ≤ 8
  bn : b ≠ 0
  kn : κ ≠ 0

variable [CharZero K] [IsAlgClosed K] {P Q H R : Plane K} {z a J : K}

theorem Sheet.model (h : Sheet P Q R f g a J) :
    ∃ (F G p q t u : Polynomial K) (κ : K),
      Model F G p q t u (g.coeff 2) (g.coeff 1) (g.coeff 0) κ := by
  obtain ⟨T,U,ht,hu,he⟩ := h.exchange
  have hs := angular_source ht.heavy_bound hu.heavy_bound h.gm h.gd he
  have hl : Layers (strip 3 T 0) (strip 4 U 0) (strip 3 T 1) (strip 4 U 1)
      (strip 3 T 2) (strip 4 U 2) (J/2*(a^2)⁻¹) := by
    simp only [strip,coeffX_zero]
    exact read hs
  have hk := mul_ne_zero (div_ne_zero h.jn (show (2:K) ≠ 0 by norm_num))
    (inv_ne_zero (pow_ne_zero 2 h.nz))
  obtain ⟨df,dg⟩ := hl.degrees hk (ht.cap 0) (hu.cap 0)
  exact ⟨_,_,_,_,_,_,_,hl,ht.constraints,(ht.constants (by decide)).1,
    (hu.constants (by decide)).1,df,dg,ht.cap 1,hu.cap 1,ht.cap 2,hu.cap 2,
    by rw [coeff_zero_eq_eval_zero]; exact h.nonzero,hk⟩

theorem model (h : Branch P Q H z 50 3 4 35 15 5 2 5 3 7) :
    ∃ (f g p q t u : Polynomial K) (d c b κ : K), Model f g p q t u d c b κ := by
  obtain ⟨P,Q,R,f,a,J,hd⟩ := input h
  obtain ⟨U,V,S,hs,hp,hq⟩ := hd.lower
  obtain ⟨g,hg⟩ := hs.cubic hp hq
  obtain ⟨_,_,_,_,_,_,_,hf⟩ := hg.model
  exact ⟨_,_,_,_,_,_,_,_,_,_,hf⟩

end J2.TwoHundred.Seven
