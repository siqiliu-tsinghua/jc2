module

public import J2.Cluster.Focus

/-! # An index carried by *all* the orders of the preceding column -/

@[expose] public section
noncomputable section
open Polynomial
open scoped Classical
namespace J2.Cluster
open Opposite

variable {K : Type*} [Field K] {P Q H : Plane K} {a b r s D c k d e i n : ℕ}
  {l : List ℕ} {f L : Polynomial K} {α : K}

/-- The reduction of the next slope must divide this index. -/
def Parent (P : Plane K) (r D n : ℕ) : Prop :=
  ∀ d e : ℕ, d ∣ e*D → (∀ z : K, (↑(r*d:ℕ) : ℤ) ∣ e*((border P).rootMultiplicity z:ℤ)) →
    d ∣ e*n

theorem index (hf : f ≠ 0) (hr : 0 < r) (hα : α ≠ 0) (z : K)
    (hb : border P = C α*(f.comp (X+C z))^r)
    (ho : ∀ i ∈ l, ∃ x : K, f.rootMultiplicity x = i) :
    Parent P r D (GD.common D l) := by
  intro d e hd h
  rw [mul_comm]
  apply GD.dvd_common (by rwa [mul_comm])
  intro j hj
  obtain ⟨x,hx⟩ := ho j hj
  have ht := mt (comp_X_add_C_eq_zero_iff (t := z)).mp hf
  have he := h (x-z)
  rw [hb,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hα) (pow_ne_zero r ht)),
    rootMultiplicity_C,zero_add,order_pow ht,order_comp hf (by simp),eval_add,eval_X,eval_C,
    sub_add_cancel,hx] at he
  rw [mul_comm]
  exact cancel_step hr he

theorem transfer {U : Plane K} (hp : Parent P r D n) (hu : border U = border P) :
    Parent U r D n := by
  intro d e hd h
  exact hp d e hd (by rwa [hu] at h)

theorem divD (u : Cut r s D c k a b d e) (hh : D < c*k) (hd : d ∣ c*k-D) :
    d ∣ e*D := by
  have he : e*D = c*d + a*(c*k-D) := by
    rw [Nat.mul_sub]
    have hn := Nat.mul_le_mul_left a hh.le
    have hh' : e*D+a*D = c*d+a*(c*k) := by
      rw [← add_mul,u.source,mul_left_comm a c,← mul_add,u.weight]
      ring
    omega
  rw [he]
  exact dvd_add (dvd_mul_left _ _) (hd.mul_left _)

variable [CharZero K] [IsAlgClosed K]

theorem Parent.force (hp : Parent P r D n) (h : Chart P Q r s D c k)
    (t : Tie P Q r s k a b) (u : Cut r s D c k a b d e)
    (hd : d ∣ c*k-D) (hH : Split P Q H r s k a b)
    (hm : ∀ z : K, (col H).rootMultiplicity z ≠ k) :
    d ∣ e*n := hp d e (divD u h.heavy hd) (back h t u hH hm)

theorem realize (hf : f ≠ 0) (ho : Orbits (GD.unitLeading f) L b i)
    (hj : n ∈ masses L) : ∃ x : K, x ≠ 0 ∧ f.rootMultiplicity x = n := by
  obtain ⟨a,ha,rfl⟩ := (masses_mem L).mp hj
  have hh : a ≠ 0 := by
    intro h₀; subst a
    exact ho.nz ((mem_roots ho.ne).mp (Multiset.mem_toFinset.mp ha))
  obtain ⟨x,hx,h₁⟩ := ho.realize a hh
  exact ⟨x,hx,by rwa [GD.unit_order hf] at h₁⟩

theorem of_orbits (hf : f ≠ 0) (hr : 0 < r) (hα : α ≠ 0) (z : K)
    (hb : border P = C α*(f.comp (X+C z))^r) (ho : Orbits (GD.unitLeading f) L b i) :
    Parent P r D (GD.common D (i :: masses L)) := by
  apply index hf hr hα z hb
  intro j hj
  rcases List.mem_cons.mp hj with rfl|hj
  · exact ⟨0,by rw [← GD.unit_order hf,ho.order_zero]⟩
  obtain ⟨x,_,hx⟩ := realize hf ho hj
  exact ⟨x,hx⟩

end J2.Cluster
