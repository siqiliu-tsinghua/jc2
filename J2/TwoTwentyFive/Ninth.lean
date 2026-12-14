module

public import J2.Poles.PowerSum
public import J2.ThreeCycle.Split
public import J2.Cover.Masses
public import J2.Cover.Full

/-! # One or two sixfold centres with two common residue indices -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFive
open Polynomial Poles Residue

open ThreeCycle

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R : Plane K}
    {f : Polynomial K} {J z : K} {xs : List K}

theorem ninth_column (h : Data 2 3 15 4 15 6 P Q R f J) (h₀ : f.rootMultiplicity 0 = 3)
    (hn : (0::xs).Nodup) (hx : ∀ z ∈ xs, f.rootMultiplicity z = 6)
    (hl : ∀ z ∉ xs, f.rootMultiplicity z ≤ 3)
    (hd : xs.length = 1 ∨ xs.length = 2) : False := by
  obtain ⟨w,hw,hv⟩ := h.power_sum (G := 150) (H := 225) (p := 1) (i := 18)
    (j := 78) (N := 240) (by decide) (by omega) (by decide) hn hx
    rfl rfl (by decide) rfl (by decide) (by decide)
    (by intro a ha _; have := hl a ha; constructor <;> omega)
  obtain ⟨u,hu,ht⟩ := h.power_sum (G := 150) (H := 225) (p := 3) (i := 107)
    (j := 529) (N := 240) (by decide) (by omega) (by decide) hn hx
    rfl rfl (by decide) rfl (by decide) (by decide)
    (by intro a ha _; have := hl a ha; constructor <;> omega)
  have hc (a : K) (ha : a ∈ xs) : Law J (w a) (u a) := by
    exact six (h.chart (hx a ha) (by decide))
      (Cluster.parent_of_order (by decide) h.monic.ne_zero h.first (dvd_of_eq h₀) a)
      h.jn (h.centered a) (by simpa only [pow_one] using hv a ha) (ht a ha)
  rcases hd with hd|hd
  · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hd
    exact (hc a (by simp)).1 (by simpa using hw)
  obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp hd
  exact (hc a (by simp)).incompatible (hc b (by simp)) h.jn
    (by simpa using hw) (by simpa using hu)

theorem ninth (h : Branch P Q R z 75 2 3 60 15 5 1 15 4 6) : False := by
  obtain ⟨_,_,_,_,g,_,_⟩ := Cover.full h (γ := 6) rfl rfl
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hc := h.corners ho hz
  rw [show (Sieve.Edge.mk 60 15 5 1 15 4 6).corners 2 3 =
    [(0,[6,3,3]),(0,[6,6])] by decide +kernel] at hc
  have hm : Opposite.masses L = [6,3,3] ∨ Opposite.masses L = [6,6] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hc
    exact hc.imp And.right And.right
  have ht := h.column_positions ho
  have h₀ : (GD.unitLeading (col R)).rootMultiplicity 0 = 3 := by
    rw [ht.order_zero,← Opposite.masses_total]
    rcases hm with hm|hm <;> rw [hm] <;> decide
  obtain ⟨xs,hn,hd,hh,hl⟩ := Cover.large ht 3
  apply ninth_column g h₀ hn
  · intro a ha
    obtain ⟨he,hk⟩ := hh a ha
    rcases hm with hm|hm <;> rw [hm] at he <;> simp at he <;> omega
  · intro a ha
    by_cases he : a = 0
    · subst a; exact h₀.le
    exact hl a he ha
  rw [hd]
  rcases hm with hm|hm <;> rw [hm] <;> decide

end J2.TwoTwentyFive
