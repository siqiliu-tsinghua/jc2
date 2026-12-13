module

public import J2.GD.Positive.Normalize
public import J2.Crossing.PowerColumn
public import J2.Local.Child

/-! # Applying the position theorems to the actual common faces -/

@[expose] public section
noncomputable section
namespace J2

variable {K : Type*} [Field K] {P Q H : Plane K} {z : K}
  {g r s M B u v D c k a b d e j : ℕ}

theorem Branch.row_degree (h : Branch P Q H z g r s M B u v D c k) :
    (row H).natDegree = M := by
  have hc := profile_top h.homogeneous (by decide : (1:Fin 2) ≠ 0)
    (by rw [mixed_zero]; have := h.edge.pos; omega) h.base_ne
  change Top (axis 1) H (col H).natDegree at hc
  rw [h.col_degree] at hc
  have h' := h.homogeneous
  rw [h.edge.cast_weight] at h'
  have ht := mixed_extreme_x h.crossing.up h.crossing.vp h' hc
  have hr := profile_top h.homogeneous (by decide : (0:Fin 2) ≠ 1)
    (by rw [mixed_one]; have := h.edge.up; omega) h.base_ne
  rw [profile_zero] at hr
  exact Nat.cast_injective (hr.unique ht)

theorem EdgeData.index (h : EdgeData g M B u v D c k) (he : c*M = D*(1+u*j)) :
    j = (M-B)/D := by
  have hm : c*M = D + u*(M-B) := by
    rw [h.sum,Nat.sub_mul,Nat.mul_sub]
    have := h.dp; have := h.weight; have := Nat.mul_le_mul_left u h.above.le
    omega
  rw [hm,mul_add,mul_one,mul_left_comm D u j] at he
  have h₁ := Nat.mul_left_cancel h.up (Nat.add_left_cancel he)
  rw [h₁,Nat.mul_div_cancel_left _ h.dp]

variable [CharZero K]

theorem Branch.row_clock (h : Branch P Q H z g r s M B u v D c k) :
    ∃ S : Polynomial K, Clock c D (row H) S (u:K) := by
  obtain ⟨p,_,hp,_,he,_⟩ := h.powers
  have hx := h.minimal.keller.aux h.leading_left
    (Nat.cast_pos.mpr (Nat.mul_pos h.degrees.left_pos h.edge.dp))
    (by rw [h.edge.cast_sum]; exact Int.natCast_nonneg c)
  rw [he] at hx
  obtain ⟨G,hG,hj⟩ := hx.of_power h.base_ne hp h.degrees.left_pos
  rw [h.edge.sum]
  exact ⟨row G,mixed_clock h.edge.up h.edge.slope h.edge.dp h.homogeneous h.base_ne hG hj⟩

variable [IsAlgClosed K]

theorem Branch.positions (h : Branch P Q H z g r s M B u v D c k) :
    ∃ L κ, GD.Positions c D u ((M-B)/D) ((row H).rootMultiplicity 0) (row H) L κ ∧
      L.rootMultiplicity (z^u) = k := by
  obtain ⟨S,hS⟩ := h.row_clock
  have hs : GD.Supported u (row H).natDegree (row H) := by
    intro i hi
    have h₁ : (row H).coeff (row H).natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hS.nz
    obtain ⟨j,hj⟩ := mixed_steps h.edge.primitive h.edge.up h.edge.pos h.homogeneous hi h₁
      (Polynomial.le_natDegree_of_ne_zero hi)
    exact (Nat.modEq_iff_dvd' (Polynomial.le_natDegree_of_ne_zero hi)).mpr
      ⟨j,by omega⟩
  have hn : (row H).rootMultiplicity 0 < (row H).natDegree := by
    apply (order_le_degree _ _).lt_of_ne
    intro he
    obtain ⟨q,hq,hq'⟩ := full_multiplicity hS.nz rfl he
    have hz := (Polynomial.rootMultiplicity_pos hS.nz).mp (h.order.symm ▸ h.edge.kp :
      0 < (row H).rootMultiplicity z)
    rw [Polynomial.IsRoot,hq'] at hz
    simp [hq,h.root_ne] at hz
  obtain ⟨j,L,κ,he,hp⟩ := GD.positions hS hs (by have := h.edge.pos; have := h.edge.slope; omega) hn
  rw [h.row_degree] at he
  rw [h.edge.index he] at hp
  exact ⟨L,κ,hp,by rw [← hp.orbits.order h.root_ne,GD.unit_order hS.nz,h.order]⟩

theorem Chart.positions (h : Chart P Q r s D c k) (t : Tie P Q r s k a b)
    (cut : Cut r s D c k a b d e) (hs : Split P Q H r s k a b)
    (hb : 1 < b) (hn : (col H).rootMultiplicity 0 < k) :
    ∃ L κ, GD.Positions e d b ((c*k-D)/d) ((col H).rootMultiplicity 0) (col H) L κ := by
  obtain ⟨S,hS,_⟩ := h.clock t cut hs
  obtain ⟨j,L,κ,he,hp⟩ := GD.positions hS (d := k)
    (fun _ hi => hs.column_class cut.coprime hi) hb (by rwa [hs.degree t.bp])
  rw [hs.degree t.bp] at he
  have hw : d*j = c*k-D := by
    apply Nat.mul_left_cancel cut.bp
    rw [Nat.mul_sub,← mul_assoc b c,← cut.source,add_mul,← cut.weight,
      he,mul_add,mul_one,mul_left_comm d b]
    omega
  rw [← hw,Nat.mul_div_cancel_left _ cut.dp]
  exact ⟨L,κ,hp⟩

end J2
