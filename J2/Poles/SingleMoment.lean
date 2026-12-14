module

public import J2.Residue.SelectRational
public import J2.Residue.DoubleMoment
public import J2.Residue.CarryPowers
public import J2.Poles.Five
public import J2.Poles.EndForm
public import J2.Poles.Face

/-! # Extracting the leading moment at a unique multiple root -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q G R S : Plane K}
    {r s p D c B γ k w i N a b m n : ℕ} {J v : K} {f : Polynomial K}

theorem Bound.initial_mul (hg : Bound (inward a b) G (-((a:ℤ)*w)))
    (hq : Bound (inward a b) Q (-((a:ℤ)*n))) :
    Bound (inward a b) (G*Q) (-((a:ℤ)*↑(w+n:ℕ))) ∧
    initialCol (G*Q) a b (w+n) = initialCol G a b w * initialCol Q a b n := by
  unfold initialCol
  rw [Nat.cast_add,mul_add,neg_add,hg.reindex_mul hq,map_mul]
  exact ⟨hg.mul hq,rfl⟩

def MomentLead (a b w : ℕ) (G : Plane K) : Prop :=
  Bound (inward a b) G (-((a:ℤ)*w)) ∧ initialCol G a b w = X^w

theorem MomentLead.y (K : Type*) [Field K] (a b : ℕ) : MomentLead a b 1 (J2.y K) := by
  have hy : Bound (inward a b) (J2.y K) (-((a:ℤ)*↑(1:ℕ))) := by
    simpa using bound_y K (inward a b)
  refine ⟨hy,?_⟩
  rw [initialCol,hy.border_reindex,Nat.cast_one,mul_one,pow_one]
  exact face_y K (inward a b)

theorem MomentLead.quad {α : K} (hab : a < b) : MomentLead a b 2 (quadWeight α) := by
  obtain ⟨hy,he⟩ := MomentLead.y K a b
  have hx := (bound_x K (inward a b)).C_mul α
  have hl : inward a b 0 < -((a:ℤ)*↑(1:ℕ)) := by rw [inward_zero]; omega
  have hv := hy.sub (hx.mono hl.le)
  have hz : initialCol (J2.y K-MvPolynomial.C α*x K) a b 1 = X := by
    rw [initialCol,hv.border_reindex,map_sub,hx.face_zero hl,sub_zero]
    rw [initialCol,hy.border_reindex,pow_one] at he
    exact he
  obtain ⟨hb,hd⟩ := hy.initial_mul hv
  exact ⟨hb,hd.trans (by rw [he,hz,pow_one,sq])⟩

variable [CharZero K] [IsAlgClosed K]

theorem Poles.Face.single_moment (h : Face r s D c B P Q f J)
    (g : Piece (P^p) (G*Q) R S (p*(r*B)) N) (hb : border R = border (P^p)) (hp : 0 < p)
    (hz : f.rootMultiplicity 0 = k) (hk : 0 < k) (hm : k < B)
    (hs : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ 1)
    (hc : c*(p*r) ≤ p*(r*D)) (hi : i+2*(p*(r*D)) < N)
    (ht : ((p*(r*D):ℕ)+i-(s*D:ℕ):ℤ)*↑(p*r:ℕ) < ↑(p*(r*D):ℕ))
    (he : entry S i (p*(r*B)-1) = 0) :
    Value (P^p) (G*Q) (p*(r*k)) N i 0 := by
  have hr : 0 < r := by have := h.left; omega
  have ho (t : K) : (border (P^p)).rootMultiplicity t = p*(r*f.rootMultiplicity t) := by
    rw [map_pow,h.first,order_pow (pow_ne_zero _ h.monic.ne_zero),order_pow h.monic.ne_zero]
  have hv := g.select_rational (by rw [hb,ho,hz])
    (Nat.mul_pos hp (Nat.mul_pos hr hk))
    (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hm hr) hp)
    hi ((h.source.multiple G).denominator hp) (by
      intro t hn ht'
      have h₁ : f.rootMultiplicity t = 1 := by
        rw [hb,ho] at ht'
        have := hs t hn
        by_contra hs'
        rw [show f.rootMultiplicity t = 0 by omega,mul_zero,mul_zero] at ht'
        omega
      rw [hb,ho,h₁,mul_one]
      exact ⟨by exact_mod_cast hc,ht⟩)
  simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply,he] using hv

theorem Poles.Data.single_moment (h : Data r s D c B γ P Q R f J)
    (g : Table (P^p) (G*Q) S (p*(r*B)) (w+s*B) γ) (hp : 0 < p)
    (hz : f.rootMultiplicity 0 = k) (hk : 0 < k) (hm : k < B)
    (hs : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ 1)
    (hc : c*(p*r) ≤ p*(r*D)) (hi : i+2*(p*(r*D)) < N)
    (ht : ((p*(r*D):ℕ)+i-(s*D:ℕ):ℤ)*↑(p*r:ℕ) < ↑(p*(r*D):ℕ))
    (he : entry S i (p*(r*B)-1) = 0) :
    Value (P^p) (G*Q) (p*(r*k)) N i 0 :=
  h.toFace.single_moment (g.forward N) rfl hp hz hk hm hs hc hi ht he

omit [CharZero K] [IsAlgClosed K] in
theorem Residue.Value.weighted_power_leading (h : Value (P^p) (G*Q) (p*m) N i v)
    (hm : 0 < p*m) (ha : 0 < a) (hb : 0 < b)
    (hp : Bound (inward a b) P (-((a:ℤ)*m)))
    (hq : Bound (inward a b) Q (-((a:ℤ)*n))) (hg : MomentLead a b w G)
    (he : b*i+a*(p*m-1) = a*(w+n)) (hn : a*(p*m)+(a*(w+n)+1) ≤ b*N)
    (hd : (initialCol P a b m).natDegree = m) :
    ∃ T : Polynomial K, T.degree < ↑(p*m:ℕ) ∧
      T.coeff (p*m-1) = v*(initialCol P a b m ^ p).coeff (p*m) ∧
      initialCol P a b m ^ p ∣ X^w * initialCol Q a b n - T := by
  obtain ⟨ht,hl⟩ := hg.1.initial_mul hq
  have h' := h.leading hm ha hb (hp.inward_power p) ht he hn
    (by rw [hp.initial_power,natDegree_pow,hd])
  rwa [hp.initial_power,hl,hg.2] at h'

end J2
