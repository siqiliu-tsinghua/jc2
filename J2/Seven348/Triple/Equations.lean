module

public import J2.Seven348.Triple.Tangent

/-! # Three divisibilities encode the reduced cubic system -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Triple
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {T M G U B D E : K[X]} {z y g h k u w i j a b c d ε : K}
    {x t v : K}

def correction (T V : K[X]) (a d c : K) :=
  C a*headPart T (T+V)+C d-C c*((V^5)/ₘ T)

/-- The nine scalar conditions are the remainders of three polynomials modulo T. -/
structure Equations (x t u v a d b c : K) : Prop where
  nonzero : a ≠ 0 ∨ d ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0
  clock : cubic x t u ∣ derivative (cubic x t u)*square v^5-1
  first : let T := cubic x t u
    let V := square v
    T ∣ firstExpr X (derivative T) V (C c) (C b) (auxiliary T V) (correction T V a d c)
  second : let T := cubic x t u
    let V := square v
    T ∣ secondExpr X (derivative T) V (slope x) (C c) (C b) (auxiliary T V)
      (derivative (correction T V a d c))

theorem laws_at (p : Laws (cubic x t u) (cubic x t u+square v) U z b c)
    (h₀ : (derivative (cubic x t u)).eval z*((cubic x t u+square v).eval z)^5 = 1)
    (hT : cubic x t u ∣ derivative (cubic x t u)*square v^5-1)
    (hu : U = C c*square v^5+cubic x t u*D) :
    let T := cubic x t u
    let V := square v
    (firstExpr X (derivative T) V (C c) (C b) (auxiliary T V) D).eval z = 0 ∧
    (secondExpr X (derivative T) V (slope x) (C c) (C b) (auxiliary T V)
      (derivative D)).eval z = 0 := by
  obtain ⟨ε,g,h,ρ,τ,k,w,hρ,hτ,hk,_,hf,hl⟩ := p.localAt
  obtain ⟨h₁,h₂⟩ := mother_derivatives w v
  rw [h₁] at hρ
  rw [h₂] at hτ
  rw [w.simple] at h₀
  rw [eval_add,w.root,zero_add] at hρ hτ h₀ hk
  obtain ⟨hh,hj⟩ := potential_jet w hu
  rw [hh] at hf
  rw [hj,← slope_value w] at hl
  have ht := simplify_poles h₀ (slope_value w) w.last hρ hτ hk (clock_derivative w hT) hf hl
  dsimp only
  simpa only [firstExpr,secondExpr,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X,eval_one,
    eval_ofNat,w.simple] using ht

theorem Datum.equations [CharP K 17]
    (f : Datum (cubic x t u) (cubic x t u+square v) U B c) : ∃ a d b, Equations x t u v a d b c := by
  obtain ⟨b,hb⟩ := f.fifth_form
  have he := square_difference x t u v
  obtain ⟨a,d,hd⟩ := f.potential_form (v := v) rfl he
  have hw (z : K) (hz : (cubic x t u).eval z = 0) :=
    laws_at (f.laws hz he hb) ((f.localAt _ hz).difference he) f.clock_form hd
  refine ⟨a,d,b,?_,f.clock_form,
    f.points.dvd f.monic f.degree (fun z hz => (hw z hz).1),
    f.points.dvd f.monic f.degree (fun z hz => (hw z hz).2)⟩
  by_contra! hh
  obtain ⟨rfl,rfl,rfl,rfl⟩ := hh
  simp at hb hd
  have hu : U = 0 := by rw [← four_potential U,hd,mul_zero]
  exact f.nonzero.elim (fun h => h rfl) (fun h => h.elim (· hu) (· hb))

end J2.Seven348.Triple
