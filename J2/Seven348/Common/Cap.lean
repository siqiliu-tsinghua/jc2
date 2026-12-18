module

public import J2.Seven348.Common.Diagonal

/-! # Capped coordinates for both multiplicity patterns -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Common
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R U V W Z : Plane K} {f : K[X]} {z r J : K}
    {m k l n a b d i j E F N p q : ℕ} {I H : Fin n → ℕ} {M : ℕ → K[X]} {c : ℤ} {w : Weight}

omit [CharZero K] [IsAlgClosed K] in
theorem twin_mass (h : Twin P Q R f J) : Mass f 2 := by
  have he : group f 7 = {0,1} := by
    ext z
    rw [mem_group (by decide : 0 < 7),Finset.mem_insert,Finset.mem_singleton]
    by_cases hz : z = 0
    · simp [hz,h.leftRoot]
    by_cases hz' : z = 1
    · simp [hz',h.rightRoot]
    have := h.simple z hz hz'
    simp [hz,hz']
    omega
  refine ⟨?_,by rw [he]; simp,.inl rfl⟩
  intro z
  by_cases hz : z = 0
  · exact .inr (hz ▸ h.leftRoot)
  by_cases hz' : z = 1
  · exact .inr (hz' ▸ h.rightRoot)
  exact .inl (h.simple z hz hz')

theorem twin_cap (h : Twin P Q R f J) :
    ∃ U V W, Twin U V W f J ∧ Bound (axis 0) U 8 ∧ Bound (axis 0) V 12 := by
  obtain ⟨U,V,W,g,hu,hv⟩ := cap h.toPair (twin_mass h)
  exact ⟨U,V,W,⟨g,h.simple⟩,hu,hv⟩

omit [CharZero K] [IsAlgClosed K] in
theorem triple_mass (h : Triple P Q R f J r) : Mass f 3 := by
  have he : group f 7 = {r,0,1} := by
    ext z
    rw [mem_group (by decide : 0 < 7),Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton]
    by_cases hz : z = 0
    · simp [hz,h.leftRoot]
    by_cases hz' : z = 1
    · simp [hz',h.rightRoot]
    by_cases hr : z = r
    · simp [hr,h.third]
    have := h.simple z hz hz' hr
    simp [hz,hz',hr]
    omega
  refine ⟨?_,by rw [he]; simp [h.nz,h.ne],.inr rfl⟩
  intro z
  by_cases hz : z = 0
  · exact .inr (hz ▸ h.leftRoot)
  by_cases hz' : z = 1
  · exact .inr (hz' ▸ h.rightRoot)
  by_cases hr : z = r
  · exact .inr (hr ▸ h.third)
  exact .inl (h.simple z hz hz' hr)

theorem triple_cap (h : Triple P Q R f J r) :
    ∃ U V W, Triple U V W f J r ∧ Bound (axis 0) U 8 ∧ Bound (axis 0) V 12 := by
  obtain ⟨U,V,W,g,hu,hv⟩ := cap h.toPair (triple_mass h)
  exact ⟨U,V,W,⟨g,h.nz,h.ne,h.third,h.simple⟩,hu,hv⟩

end J2.Seven348.Common
