module

public import J2.Orbit363.Return

/-! # All intervening rows have orders divisible by 22 -/

@[expose] public section
noncomputable section
namespace J2.Orbit363
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]} {α β γ δ c₀ z₁ : K} {S W : Plane K}



def confined (P : Plane K) (r : ℕ) :=
  ∀ ⦃p q : ℕ⦄, 0 < p → 0 < q → p*r < q*88 →
    Bound (inward p q) P (-((p:ℤ)*r)) →
    ∀ u : K, 22 ∣ (col (front P r p q)).rootMultiplicity u

variable [CharZero K] [IsAlgClosed K]
namespace Sheet
variable (h : Sheet P Q R f J)
include h

theorem confined_chart (hz : (border (back P)).rootMultiplicity z = m)
    (hm : 0 < m) (hn : k*m = 88)
    (hi : border V = X+C z) (hd : MvPolynomial.pderiv 1 V = 1)
    (he : subst (x K) V (back P) = U)
    (hu : Bound (inward k 1) U (-((k:ℤ)*m)))
    (hr : 0 < r) (hs : Starts (focus k 1 m U) r) :
    confined (focus k 1 m U) r := by
  intro p q hp hq hl hw w
  have hk := Nat.pos_of_mul_pos_right (show 0 < k*m by omega)
  let u : Arc K 3 := ⟨1,k,1,V,z,by decide,by exact_mod_cast hk,by decide,hi,hd⟩
  let v : Arc K 3 := ⟨1,(p:ℤ)+q*k,q,V,z,by decide,by positivity,by exact_mod_cast hq,hi,hd⟩
  have hv : u.chart 198 P = U := he
  rw [h.rim] at hz
  have hm' : (k:ℤ)*m = 88 := by exact_mod_cast hn
  have hf := Arc.focus (v := u) (E := 22) h.top (by change 1*22 < (198:ℤ); decide)
    hm hz (by rw [hv]; exact hu) (by change 0 < (176:ℤ)-k*m; omega)
  change u.Focus P 22 198 (176-(k:ℤ)*m)
    (col (front (u.chart 198 P) m k 1)) at hf
  rw [hv,hm',show (176:ℤ)-88 = 88 by decide] at hf
  have ho : (col (front U m k 1)).rootMultiplicity 0 = r := by
    rw [row_order_zero,← hs.ord,focus,Nat.cast_one,hu.border_reindex]
    rfl
  let H := col (front (focus k 1 m U) r p q)
  have hdg : H.natDegree = r := hs.front_degree hp hq
  have hr' := return_layer hu hs hn hq hw
  have ht : Arc.Route P 22 198 v (q*88-p*(r:ℤ)) H := by
    refine (Arc.Route.first hf).step rfl rfl ?_ ?_ ?_ (hr.trans_eq hdg.symm)
      (hdg.trans ho.symm) ?_
    · change 0 < 1*((p:ℤ)+q*k)-k*q
      rw [one_mul,mul_comm (k:ℤ),add_sub_cancel_right]
      exact_mod_cast hp
    · change Layer _ _ 176 (u.chart 198 P) _ H
      rw [hv]
      exact hr'
    · rw [sub_pos]; exact_mod_cast hl
    · rw [hdg]; dsimp only [u,v]; ring
  have hh := ht.orders_at h.tall (layer_border h.second (pow_ne_zero _ h.monic.ne_zero) _)
    h.jn rfl h.equation (by decide) (by decide) w
  change 22 ∣ H.rootMultiplicity w
  omega

theorem confined_child (hz : (border (back P)).rootMultiplicity z = m) (hm : 0 < m)
    (hn : k*m = 88) (hr : 0 < r) (hs : Starts (center t (focus k 1 m (center z (back P)))) r)
    (δ : K) :
    confined (subst (x K) (shiftY 2 δ) (center t (focus k 1 m (center z (back P))))) r := by
  have hk := Nat.pos_of_mul_pos_right (show 0 < k*m by omega)
  obtain ⟨h₁,e₁⟩ := shift_focus (h.first_width hz hm hn) t 0
  obtain ⟨h₂,e₂⟩ := shift_focus h₁ δ 2
  rw [e₁,show subst (x K) (shiftY 0 t) = center t by simp [shiftY,center]] at e₂
  have h₃ : Starts (subst (x K) (shiftY 2 δ) (center t (focus k 1 m (center z (back P))))) r := by
    constructor
    · rw [border_shear _ (by decide)]; exact hs.ne
    · rw [border_shear _ (by decide)]; exact hs.ord
  rw [← e₂] at h₃ ⊢
  refine h.confined_chart (V := shiftY (k+2) δ + MvPolynomial.C t*x K^k + MvPolynomial.C z)
    hz hm hn ?_ ?_ ?_ h₂ hr h₃
  · simp [shiftY,hk.ne']
  · simp [shiftY,x,y]
  · simp [shiftY,center,subst_subst]

end Sheet

end J2.Orbit363
