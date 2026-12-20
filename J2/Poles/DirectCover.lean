module

public import J2.Poles.DirectMoments
public import J2.Cover.Full
public import J2.Cover.Orbit

/-! # Reading a direct slope from a finite row of the path table -/

@[expose] public section
noncomputable section
namespace J2.Poles.Direct
open Polynomial Residue Poles

variable {K : Type*} [Field K]
    {P Q R U V G : Plane K} {f g A B W : K[X]} {z v J u y₀ : K}
    {r s D c k γ H a b d m n N i j t l : ℕ}

open scoped Classical

variable [CharZero K] [IsAlgClosed K] {L : Plane K} {g₀ M u₀ v₀ : ℕ}

theorem limits (h : Branch P Q L z g₀ r s M H u₀ v₀ D c k)
    (hd : D < c*(l+1))
    (hc : ((Sieve.Edge.mk M H u₀ v₀ D c k).corners r s).all
      (fun t => t.2.all (fun i => decide (i = k ∨ i ≤ l))) = true) :
    ∀ x, (GD.unitLeading (col L)).rootMultiplicity x ≠ k →
      (GD.unitLeading (col L)).rootMultiplicity x ≤ l := by
  obtain ⟨F,_,ho,hz⟩ := h.positions
  have hh := h.column_positions ho
  intro x hx
  by_cases hn : x = 0
  · rw [hn]
    by_contra! he
    exact hd.not_ge ((Nat.mul_le_mul_left c he).trans (Cover.positive_zero h).2)
  rw [hh.order hn] at hx ⊢
  by_contra! he
  have hl := List.all_eq_true.mp hc _ (h.corners ho hz)
  exact he.not_ge ((of_decide_eq_true (List.all_eq_true.mp hl _
    ((Opposite.masses_mem F).mpr ⟨_,(GD.root_mem hh.ne).mpr (by omega),rfl⟩))).resolve_left hx)

structure Witness (r s D c H k b d m n t : ℕ) (f : K[X]) (J : K) (p : K → K) : Prop where
  monic : f.Monic
  degree : f.natDegree = H
  jn : J ≠ 0
  zero : 0 < f.rootMultiplicity 0
  small : c*f.rootMultiplicity 0 ≤ D
  clock : ∃ S, Clock c D f S 1
  nonempty : (group f k).Nonempty
  moments : InitialMoments (group f k) p t
  point : ∀ x ∈ group f k, Point r s k b d m n (amplitude f k x) J (p x)

theorem witness_at (h : Branch P Q L z g₀ r s M H u₀ v₀ D c k)
    (eq : D+v₀*g₀ = H*(u₀+v₀))
    (e : Grid r s D c k a b d m n N i)
    (w : Window r s D c H (u₀+v₀) m n N i l t)
    (hk : 0 < k) (hd : D < c*(l+1))
    (hc : ((Sieve.Edge.mk M H u₀ v₀ D c k).corners r s).all
      (fun t => t.2.all (fun i => decide (i = k ∨ i ≤ l))) = true) :
    ∃ (J : K) (p : K → K), Witness r s D c H k b d m n t (GD.unitLeading (col L)) J p := by
  obtain ⟨_,_,_,J,g,_,_⟩ := Cover.full h rfl eq
  obtain ⟨x,_,hx,_⟩ := Cover.orbit h
  obtain ⟨h₀,h₁⟩ := Cover.positive_zero h
  obtain ⟨p,hp,ht⟩ := e.moments w g hk (limits h hd hc)
  exact ⟨J,p,g.monic,g.degree,g.jn,h₀,h₁,g.clock,⟨x,(mem_group hk).mpr (hx x rfl)⟩,hp,ht⟩

theorem witness (h : Branch P Q L z g₀ r s M H u₀ v₀ D c k)
    (eq : D+v₀*g₀ = H*(u₀+v₀))
    (e : Grid r s D c k a b d m n N i)
    (w : Window r s D c H (u₀+v₀) m n N i l t)
    (hk : 0 < k) (hd : D < c*(l+1))
    (hc : ((Sieve.Edge.mk M H u₀ v₀ D c k).corners r s).all
      (fun t => t.2.all (fun i => decide (i = k ∨ i ≤ l))) = true) :
    ∃ (f : K[X]) (J : K) (p : K → K), Witness r s D c H k b d m n t f J p := by
  obtain ⟨J,p,H'⟩ := witness_at h eq e w hk hd hc
  exact ⟨_,J,p,H'⟩

variable {p : K → K}

omit [CharZero K] in
theorem Witness.complete (h : Witness r s D c H k b d m n t f J p)
    (hk : 0 < k) (hd : D < c*k) (he : H ≤ k*(t+1)+1) (hn : ∀ z ∈ group f k, p z ≠ 0) :
    (group f k).card = t+1 ∧ H = k*(t+1)+1 ∧ 0 ∉ group f k ∧ f = nodes (group f k)^k*X ∧
      ∃ L : K, L ≠ 0 ∧ ∀ z ∈ group f k, p z*(derivative (nodes (group f k))).eval z = L := by
  obtain ⟨M,hm,hf,hM⟩ := group_factor h.monic hk
  have hp := h.degree
  rw [hf,((nodes_monic _).pow _).natDegree_mul hm,natDegree_pow,nodes_degree] at hp
  have hx : f.rootMultiplicity 0 < k :=
    Nat.lt_of_mul_lt_mul_left (h.small.trans_lt hd)
  have h₀ : M.IsRoot 0 := (rootMultiplicity_pos hm.ne_zero).mp (by
    have := h.zero
    simp [hM,hx.ne,this])
  have hm₁ : 0 < M.natDegree := by
    have hu : X ∣ M := X_dvd_iff.mpr (by rw [coeff_zero_eq_eval_zero]; exact h₀)
    have := natDegree_le_of_dvd hu hm.ne_zero
    rw [natDegree_X] at this
    omega
  obtain ⟨A,ha,hA⟩ := h.moments.interpolate h.nonempty hn
  have hc : (group f k).card ≤ t+1 := by
    apply (Nat.mul_le_mul_left_iff hk).mp
    omega
  have hd' : M.natDegree = 1 := by
    have hl := Nat.mul_le_mul_left k (show t+1 ≤ (group f k).card by omega)
    omega
  have hx' : M = X := by
    have hm₀ : M.coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero]; exact h₀
    simpa [hm₀] using hm.eq_X_add_C hd'
  have hc' : (group f k).card = t+1 := by omega
  rw [hc',hd'] at hp
  rw [eq_C_of_natDegree_eq_zero (by omega : A.natDegree = 0)] at hA
  simp only [eval_C] at hA
  refine ⟨hc',hp.symm,fun hz => hx.ne ((mem_group hk).mp hz),by rwa [hx'] at hf,
    A.coeff 0,?_,fun z hz => (hA z hz).symm⟩
  obtain ⟨x,hx⟩ := h.nonempty
  rw [hA x hx]
  exact mul_ne_zero (hn x hx) (nodes_simple hx)

end J2.Poles.Direct
