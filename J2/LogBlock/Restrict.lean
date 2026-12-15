module

public import J2.LogBlock.Density

/-! # Restricting the logarithmic equation to two coprime factors -/

@[expose] public section
noncomputable section
namespace J2.LogBlock
open Polynomial IsLocalRing

variable {R : Type*} [CommRing R] {P Q U V A B : R[X]} {a b c : R} {i j e n : ℕ}

/-- The exterior denominator has been inverted modulo the product. -/
structure Block (e : ℕ) (P Q : R[X]) (b : R) (U : R[X]) : Prop where
  marker : e ≤ 1
  first : P.Monic
  second : Q.Monic
  regular : IsCoprime (product e P Q) U
  equation : density e P Q = C (5*b)*U

theorem peel [Nontrivial R] {M F D : R[X]} (hm : M.Monic) (hd : F.degree < M.degree)
    (hu : IsCoprime M U) (hv : IsCoprime M V) (he : F*V+M*D = C b*U) :
    ∃ W : R[X], IsCoprime M W ∧ F = C b*W ∧ M ∣ W*V-U := by
  obtain ⟨s,t,ht⟩ := hv
  let W := (U*t) %ₘ M
  have hh : M ∣ W*V-U := by
    rw [show W*V-U = (W-U*t)*V + U*(s*M+t*V-1)-M*(U*s) by ring,ht,sub_self,mul_zero,add_zero]
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_modByMonic_sub ..) _) (dvd_mul_right ..)
  obtain ⟨q,hq⟩ := hh
  have hw : IsCoprime M W := by
    obtain ⟨x,y,hy⟩ := hu
    refine ⟨x-y*q,y*V,?_⟩
    linear_combination hy+y*hq
  have hd' : M ∣ F-C b*(U*t) := by
    refine ⟨s*F-D*t,?_⟩
    linear_combination t*he-F*ht
  have h' := modByMonic_eq_of_dvd_sub hm hd'
  rw [(modByMonic_eq_self_iff hm).mpr hd,C_mul',smul_modByMonic,← C_mul'] at h'
  exact ⟨_,hw,h',q,hq⟩

theorem Block.divide [Nontrivial R] (h : Block e (P*A) (Q*B) b U)
    (hp : P.Monic) (hq : Q.Monic) (ha : A.Monic) (hb : B.Monic)
    (hc : IsCoprime (product e P Q) (A*B)) :
    (∃ V, Block e P Q b V ∧ product e P Q ∣ V*(A*B)-U) ∧
    (∃ W, Block 0 A B b W ∧ A*B ∣ W*product e P Q-U) := by
  have hr := h.regular
  rw [show product e (P*A) (Q*B) = product e P Q*(A*B) by unfold product; ring] at hr
  have he := h.equation
  rw [density_mul] at he
  obtain ⟨V,hv,h₁,h₂⟩ := peel (monic_product e hp hq) (density_degree h.marker hp hq)
    hr.of_mul_left_left hc he
  rw [add_comm,mul_comm (product e P Q),mul_comm (density e P Q)] at he
  have hd := density_degree (by decide : 0 ≤ 1) ha hb
  rw [product,pow_zero,one_mul] at hd
  obtain ⟨W,hw,h₃,h₄⟩ := peel (ha.mul hb) hd hr.of_mul_left_right hc.symm he
  exact ⟨⟨V,⟨h.marker,hp,hq,hv,h₁⟩,h₂⟩,⟨W,⟨by decide,ha,hb,by simpa [product] using hw,h₃⟩,h₄⟩⟩

section
variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {F G H : O[X]} {d : O}

theorem Block.split [IsAlgClosed K] (h : Block e F G d H)
    {p q r s : E[X]} (hp : p.Monic) (hq : q.Monic) (hr : r.Monic) (hs : s.Monic)
    (hf : F.map red = p*r) (hg : G.map red = q*s) (hc : IsCoprime (product e p q) (r*s)) :
    ∃ P Q A B V W : O[X], F = P*A ∧ G = Q*B ∧
      P.map red = p ∧ Q.map red = q ∧ A.map red = r ∧ B.map red = s ∧
      Block e P Q d V ∧ Block 0 A B d W ∧ product e P Q ∣ V*(A*B)-H ∧ A*B ∣ W*product e P Q-H := by
  obtain ⟨P,A,rfl,hP,hA,hP',hA'⟩ := lift_pair h.first hp hr hf
  obtain ⟨Q,B,rfl,hQ,hB,hQ',hB'⟩ := lift_pair h.second hq hs hg
  have ht : IsCoprime (product e P Q) (A*B) := by
    apply lift_coprime (monic_product e hP hQ)
    simpa only [product,Polynomial.map_mul,Polynomial.map_pow,map_X,hP',hQ',hA',hB'] using hc
  obtain ⟨⟨V,hv,hv'⟩,⟨W,hw,hw'⟩⟩ := h.divide hP hQ hA hB ht
  exact ⟨P,Q,A,B,V,W,rfl,rfl,hP',hQ',hA',hB',hv,hw,hv',hw'⟩

end

end J2.LogBlock
