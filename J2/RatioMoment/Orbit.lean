module

public import J2.RatioMoment.Zero
public import J2.Cover.Full
public import J2.Cover.Orbit
public import J2.Cluster.Unique

/-! # An unweighted quotient test at a single heavy orbit -/

@[expose] public section
noncomputable section
namespace J2.RatioMoment
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {f : K[X]} {z : K}
    {g M B u v D c r s k p q l a e i N : ℕ}

omit [CharZero K] in
theorem parent_degree (hr : 0 < r) (hf : f ≠ 0) (hp : border P = f^r) (hd : f.natDegree = B)
    (z : K) : Parent (center z P) r D B := by
  classical
  intro d e h₀ h
  rw [← hd,← GD.degree_sum,Finset.mul_sum]
  exact Finset.dvd_sum (fun x _ => parent_of_order hr hf hp
    (dvd_refl (f.rootMultiplicity x)) z d e h₀ h)

/-- For a single heavy orbit the available trace and the light point bound
depend only on the excess e of the test index over the relative weight. -/
theorem orbit (h : Branch P Q H z g r s M B u v D c k)
    (hγ : D+v*g = B*(u+v)) (hp : 0 < p)
    (ha : a*u ≡ 1 [MOD v]) (he : e ≡ u [MOD v])
    (h₀ : D < c*(l+1)) (h₁ : B < v*((l+1)+k))
    (hl : c*l ≤ D) (hd : e*l < D) (hb : D < e*B)
    (hi : p*(r*D)+i = s*D*q+e) (hn : i+2*(p*(r*D)) < N) :
    ∃ U V : Plane K, Chart U V r s D c k ∧ Parent U r D B ∧
      Value (U^p) (V^q) (p*(r*k)) N i 0 := by
  obtain ⟨U,V,R,J,t,hU,hV⟩ := Cover.full h rfl hγ
  obtain ⟨w,hw,ho,hm⟩ := Cover.orbit h
  obtain ⟨hz,hz'⟩ := Cover.positive_zero h
  have hr := Nat.zero_lt_of_lt t.left
  have hg := h.edge.up
  have hB := h.edge.height
  have hk := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h.edge.heavy)
  have hc : ((↑(u+v:ℕ):ℤ)-c)*↑(r*B:ℕ) ≤ ↑(r*(v*g):ℕ) := by
    have hsum := h.edge.sum
    have hlt := h.edge.slope
    have hgg : B+B ≤ g := by have := h.edge.limit; have := h.edge.above; omega
    have ht := Nat.mul_le_mul_left r (Nat.mul_le_mul_left v hgg)
    zify at ht
    rw [hsum,Nat.cast_sub hlt.le]
    push_cast
    linear_combination ht
  have hlim : s*D*q*(p*(r*B))+p*(r*D) < i*(p*(r*B))+p*(r*D)*(p*(r*B)) := by
    have ht := Nat.mul_lt_mul_of_pos_left hb (Nat.mul_pos hp hr)
    zify at hi ht ⊢
    linear_combination ht - p*r*B*hi
  obtain ⟨W,T,hW,hT⟩ := zero t (Nat.mul_pos hr (by omega)) (by omega)
    (E := r*(v*g)) (F := s*(v*g)) (by rw [← mul_add,hγ,mul_assoc])
    (by rw [← mul_add,hγ,mul_assoc]) hc hp hlim N
  have hW' := hW.border_of_degree (by omega) (t.table.monic.pow p).border_monic
    (t.table.monic.pow p).border_degree (one_ne_zero (α := K)) (by simp)
  rw [map_pow,t.first,← pow_mul,mul_comm r p] at hW'
  rw [← mul_assoc] at hW
  rw [← mul_assoc] at hT
  refine ⟨_,_,t.chart (ho w rfl) h.edge.heavy,
    parent_degree hr t.monic.ne_zero t.first t.degree _,?_⟩
  rw [← map_pow,← map_pow,← mul_assoc]
  refine Cover.orbit_zero hW hW' t.monic t.degree ((rootMultiplicity_pos t.monic.ne_zero).mp hz)
    (Nat.mul_pos hp hr) (hU.pow p) (hV.pow q) h.edge.pos ha ?_ hk (by omega) hw
    (ho w rfl) ho ?_ hT
  · rw [mul_comm (r*D),hi]
    exact he.add_left _
  intro y hy hy'
  let n := (GD.unitLeading (col H)).rootMultiplicity y
  have hle : n ≤ l := by
    by_contra! hlt
    rcases eq_or_ne y 0 with rfl|hy₀
    · exact h₀.not_ge ((Nat.mul_le_mul_left c hlt).trans hz')
    exact h₁.not_ge ((Nat.mul_le_mul_left v (Nat.add_le_add_right hlt _)).trans (hm y hy₀ hy'))
  rintro v' ⟨_,_,hA,hA',hv⟩
  by_contra hv'
  have hlow : (c:ℤ)*↑(p*r*n:ℕ) ≤ ↑(p*(r*D):ℕ) := by
    have ht := Nat.mul_le_mul_left (p*r) ((Nat.mul_le_mul_left c hle).trans hl)
    zify at ht
    push_cast
    linear_combination ht
  have hh := hA.rational_weight (Nat.mul_pos (Nat.mul_pos hp hr) hy) hA' hn
    (hv.trans_ne hv') (((t.source.power q).denominator hp).centered y) hlow
  have hx : (↑(p*(r*D):ℕ)+i-↑(s*D*q:ℕ):ℤ) = e := by omega
  rw [hx] at hh
  have ht := Nat.mul_lt_mul_of_pos_left ((Nat.mul_le_mul_left e hle).trans_lt hd) (Nat.mul_pos hp hr)
  change ↑(p*(r*D):ℕ) ≤ (e:ℤ)*↑(p*r*n:ℕ) at hh
  zify at ht
  push_cast at hh
  exact (show (e:ℤ)*(p*r*n) < p*(r*D) by linear_combination ht).not_ge hh

end J2.RatioMoment
