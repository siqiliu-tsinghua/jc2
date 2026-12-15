module

public import J2.TripleTrace.Six
public import J2.Poles.PowerSum
public import J2.Cover.Masses
public import J2.Cover.Full

/-! # One or two sixfold centres at degree 288 -/

@[expose] public section
noncomputable section
namespace J2.TripleTrace
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W : Plane K} {J u v w p q z : K}
    {f g : K[X]} {D c m n a b i j N : ℕ}

variable {xs : List K}

theorem column (h : Data 3 4 8 3 16 5 P Q R f J) (h₀ : f.rootMultiplicity 0 = 2)
    (hn : (0::xs).Nodup) (hx : ∀ z ∈ xs, f.rootMultiplicity z = 6)
    (hl : ∀ z ∉ xs, f.rootMultiplicity z ≤ 2)
    (hd : xs.length = 1 ∨ xs.length = 2) : False := by
  obtain ⟨w,hw,hv⟩ := h.power_sum (G := 216) (H := 288) (p := 1) (i := 10)
    (j := 75) (N := 240) (by decide) (by omega) (by decide) hn hx
    rfl rfl (by decide) rfl (by decide) (by decide)
    (by intro a ha _; have := hl a ha; constructor <;> omega)
  obtain ⟨u,hu,ht⟩ := h.power_sum (G := 216) (H := 288) (p := 3) (i := 73)
    (j := 652) (N := 240) (by decide) (by omega) (by decide) hn hx
    rfl rfl (by decide) rfl (by decide) (by decide)
    (by intro a ha _; have := hl a ha; constructor <;> omega)
  have hc (a : K) (ha : a ∈ xs) : Law J (w a) (u a) := by
    obtain ⟨g,hg,hg'⟩ := order_factor h.monic.ne_zero a
    rw [hx a ha] at hg
    exact six (h.chart (hx a ha) (by decide))
      hg' (centered_top h.first hg) (centered_top h.second hg) h.jn (h.centered a) (by simpa only [pow_one] using hv a ha) (ht a ha)
  rcases hd with hd|hd
  · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hd
    exact (hc a (by simp)).1 (by simpa using hw)
  obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp hd
  exact (hc a (by simp)).incompatible (hc b (by simp)) h.jn
    (by simpa using hw) (by simpa using hu)

theorem seventeenth (h : Branch P Q R z 72 3 4 56 16 4 1 8 3 6) : False := by
  obtain ⟨_,_,_,_,g,_,_⟩ := Cover.full h (γ := 5) rfl rfl
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hc := h.corners ho hz
  rw [show (Sieve.Edge.mk 56 16 4 1 8 3 6).corners 3 4 =
    [(0,[6,2,2,2,2]),(0,[6,6,2])] by decide +kernel] at hc
  have hm : Opposite.masses L = [6,2,2,2,2] ∨ Opposite.masses L = [6,6,2] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hc
    exact hc.imp And.right And.right
  have ht := h.column_positions ho
  have h₀ : (GD.unitLeading (col R)).rootMultiplicity 0 = 2 := by
    rw [ht.order_zero,← Opposite.masses_total]
    rcases hm with hm|hm <;> rw [hm] <;> decide
  obtain ⟨xs,hn,hd,hh,hl⟩ := Cover.large ht 2
  apply column g h₀ hn
  · intro a ha
    obtain ⟨he,hk⟩ := hh a ha
    rcases hm with hm|hm <;> rw [hm] at he <;> simp at he <;> omega
  · intro a ha
    by_cases he : a = 0
    · subst a; exact h₀.le
    exact hl a he ha
  rw [hd]
  rcases hm with hm|hm <;> rw [hm] <;> decide

end J2.TripleTrace
