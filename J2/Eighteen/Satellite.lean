module

public import J2.OneFortyFour.Five
public import J2.Cluster.Normalized

/-! # The common fivefold residue for a single satellite orbit -/

@[expose] public section
noncomputable section
namespace J2.Eighteen
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V B W : Plane K} {f g L : K[X]} {v w J z a b : K}
    {i j k m n l d c N : ℕ}
/-- A fivefold centre and a single orbit of simple roots. The value at
index two on the whole chart is forced by the fivefold centre. -/
theorem satellite {r t' : ℕ} (h : Chart P Q 2 3 r t' n) (t : Tie P Q 2 3 n i j)
    (u : Cut 2 3 r t' n i j d c) (s : Split P Q H 2 3 n i j) (hn' : n = 5+j) (hc : d < c)
    (hz : (col H).rootMultiplicity 0 = 5)
    (heavy : ∀ {U V : Plane K} {v : K}, Chart U V 2 3 d c 5 → Value U V 10 75 2 v → v ≠ 0)
    (light : ∀ {U V : Plane K} {v : K}, Chart U V 2 3 d c 1 → Value U V 2 75 2 v → v = 0)
    (hv : AtIndex (focus i j (2*n) P) (focus i j (3*n) Q) (2*n) 75 2 0) : False := by
  obtain ⟨B,R,hr,he⟩ := hv
  have hj := t.bp
  obtain ⟨hm,hd,⟨α,hα,hp⟩,_⟩ := s.normalized t
  have hn := s.col_ne t.bp
  have ho := (GD.unit_order hn 0).trans hz
  have hB := hr.border_of_degree (by omega) (hm.pow 2) (by rw [natDegree_pow,hd]) hα hp
  obtain ⟨f,U,V,v,hf,_,hf₀,_,hw,hu,hv',hs⟩ := hr.at_root hB hm hd ho
    (by decide) (by decide) (by omega) (by decide : 2 < 75)
  have hv₀ := heavy (h.child t u s 0 hz (by omega)) hv'
  have hh : entry V 2 (2*(n-5)-1) = 0 := by
    by_contra hh
    obtain ⟨z,k,A,D,hk,_,hk',ho',hw',ha',hv''⟩ := hw.local_pole
      (by omega) (by decide : 2 < 75) hh
    rw [hu,order_pow hf.ne_zero] at hk'
    have hz' : z ≠ 0 := by
      intro he
      rw [he,rootMultiplicity_eq_zero (show ¬f.IsRoot 0 from hf₀)] at hk'
      omega
    rw [hp,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hα) (pow_ne_zero _ hm.ne_zero)),
      rootMultiplicity_C,order_pow hm.ne_zero,GD.unit_order hn] at ho'
    have hl := (s.column_gaps t.coprime).mass hn hz'
    rw [hz,s.degree t.bp] at hl
    have h₁ : (col H).rootMultiplicity z ≤ 1 :=
      Nat.le_of_mul_le_mul_left (by rw [mul_one]; omega) t.bp
    have hc := h.child t u s z (show (col H).rootMultiplicity z = 1 by omega) (by omega)
    rw [show k = 2 by omega] at hw' ha' hv''
    exact hv'' (light hc ⟨A,D,hw',ha',rfl⟩)
  rw [hh,add_zero] at hs
  exact hv₀ (hs.symm.trans he)

end J2.Eighteen
