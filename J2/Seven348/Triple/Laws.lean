module

public import J2.Seven348.Triple.Operator
public import J2.Seven348.Triple.Scalar

/-! # Local laws for the first two derivatives of the potential -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Triple
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {T M G U B D E : K[X]} {z y g h k u w i j a b c d ε : K}
    {ρ τ d₀ : K}

theorem Dynamics.scalar (p : Window z T ε g h) (f : Dynamics M D B z g h (M.eval z) u w i j)
    (hm : M.eval z ≠ 0) (hD : D = 4*GD.twoFactor 2 9 1 T M U)
    (hc : D.eval z = -2*c*M.eval z) (hb : B = C c*M+C b*T)
    (h₁ : (derivative M).eval z = M.eval z*ρ)
    (h₂ : (taylor z M).coeff 2 = M.eval z*τ)
    (hr : ε*U.eval z = c) (hk : b*ε = M.eval z*k) :
    Scalar g h ρ τ k c (ε*(derivative U).eval z) (ε*(taylor z U).coeff 2) u w i j := by
  have he : B.eval z = c*M.eval z := by rw [hb,eval_add,eval_mul,eval_mul,eval_C,p.root]; ring
  have hm₁ : velocity M z g 7 = M.eval z*firstM g ρ := by
    rw [velocity,h₁,firstM]; ring
  have hm₂ : bend M z g h 7 21 = M.eval z*secondM g h ρ τ := by
    rw [bend,h₁,h₂,secondM]; ring
  obtain ⟨hd₁,hd₂⟩ := operator_jets p hD h₁ h₂ hr
  obtain ⟨hb₁,hb₂⟩ := fifth_jets p hb h₁ h₂ hk
  obtain ⟨h₀,h₁',h₅,k₀,k₁,k₅⟩ := f
  rw [hm₁] at h₀
  rw [hd₁,hc] at h₁'
  rw [hb₁,he] at h₅
  rw [hm₁,hm₂] at k₀
  rw [hm₁,hd₁,hd₂,hc] at k₁
  rw [hb₁,hb₂,he] at k₅
  constructor <;> apply mul_left_cancel₀ hm
  · linear_combination h₀
  · unfold firstD; linear_combination h₁'
  · unfold firstB; linear_combination h₅
  · linear_combination k₀
  · unfold secondD firstD; linear_combination k₁
  unfold firstB secondB; linear_combination k₅

structure Laws (T M U : K[X]) (z b c : K) : Prop where
  localAt : ∃ ε g h ρ τ k, Window z T ε g h ∧
    (derivative M).eval z = M.eval z*ρ ∧ (taylor z M).coeff 2 = M.eval z*τ ∧
    b*ε = M.eval z*k ∧ ε*U.eval z = c ∧
    ε*(derivative U).eval z = -8*k-5*c*g-5*c*ρ ∧
    ε*(taylor z U).coeff 2 = 8*k*g-6*c*g^2-6*c*g*ρ-8*c*h+3*c*ρ^2-3*c*τ

theorem Datum.laws [CharP K 17] (f : Datum T M U B c) (hz : T.eval z = 0)
    (ha : M.coeff 2-T.coeff 2 = 1) (hb : B = C c*M+C b*T) :
    Laws T M (potential U) z b c := by
  have p := f.localAt z hz
  have hd : GD.twoFactor 2 9 1 T M U = 4*GD.twoFactor 2 9 1 T M (potential U) := by
    have hh := congrArg (GD.twoFactor 2 9 1 T M) (four_potential U).symm
    rw [← map_ofNat C (n := 4),GD.twoFactor_scale,map_ofNat] at hh
    exact hh
  obtain ⟨ε,g,h,w,u,v,i,j,m⟩ := p.shape
  have h₁ := (mul_div_cancel₀ ((derivative M).eval z) p.unit).symm
  have h₂ := (mul_div_cancel₀ ((taylor z M).coeff 2) p.unit).symm
  have hk := (mul_div_cancel₀ (b*ε) p.unit).symm
  have hr := f.potential_value hz ha
  rw [w.simple] at hr
  have hl := m.scalar w p.unit hd p.first hb h₁ h₂ hr hk
  exact ⟨ε,g,h,_,_,_,w,h₁,h₂,hk,hr,hl.first,hl.second⟩

end J2.Seven348.Triple
