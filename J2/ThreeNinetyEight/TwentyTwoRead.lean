module

public import J2.ThreeNinetyEight.TwentyTwoFork
import J2.ThreeNinetyEight.FourJet
import J2.Poles.JetGap
import J2.TwoSixteen.Five

/-! # The first term of the weighted residue at the two child charts -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight.TwentyTwo
open Polynomial Residue Poles MomentOrder CommonRow Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f L A B : K[X]} {i j k m n l p q d e r : ℕ}

omit [IsAlgClosed K] [CharZero K] in
theorem weighted_zoom (t : Tie U V 2 3 k p q) (j : ℕ) :
    zoom p q (y K^j*V) = x K^(p*j+p*(3*k))*(y K^j*focus p q (3*k) V) := by
  have hh := t.second
  rw [← Nat.cast_mul] at hh
  rw [map_mul,map_pow,show zoom p q (y K) = x K^p*y K by rw [zoom,subst_y],
    zoom_eq hh,mul_pow,← pow_mul,pow_add,mul_mul_mul_comm,focus,Nat.cast_mul]

omit [CharZero K] [IsAlgClosed K] in
theorem descend (t : Tie U V 2 3 k p q)
    (hv : Value U (y K^j*V) (2*k) 512 i v) (hk : 0 < k)
    (hN : p*(2*k)+(p*j+p*(3*k)+256) ≤ q*512)
    (hj : n+(p*j+p*(3*k)) = q*i+p*(2*k-1)) :
    AtIndex (focus p q (2*k) U) (y K^j*focus p q (3*k) V) (2*k) 256 n v :=
  hv.zoom_to (by omega) t.ap t.bp t.first (weighted_zoom t _) hj hN

omit [CharZero K] [IsAlgClosed K] in
theorem width (t : Tie U V 2 3 k p q)
    (hv : Value U (y K^j*V) (2*k) 512 i v) (hk : 0 < k) (hn : v ≠ 0)
    (hl : l ≤ j) (hN : p*(2*k)+(p*l+p*(3*k)) ≤ q*512) :
    p*l+p*(3*k) ≤ q*i+p*(2*k-1) := by
  refine hv.zoom_min hn (by omega) t.ap t.bp t.first ?_ hN
  rw [weighted_zoom t]
  exact dvd_mul_of_dvd_left (pow_dvd_pow (x K) (Nat.add_le_add (Nat.mul_le_mul_left _ hl) le_rfl)) _

theorem triple (h : Chart P Q 2 3 14 7 3) (hv : Value P Q 6 256 18 0) : False := by
  obtain ⟨U,V,path,h',t⟩ := h.forced (by decide +kernel) (by decide : Nat.Coprime 9 2) rfl
  exact h'.jet_gap t FourJet.test (δ := 1) rfl (by decide) rfl (by decide) (by decide)
    (by decide) rfl (by decide) (by decide) (by decide) (by decide) rfl rfl (by decide)
    (by decide) (by decide) (by decide) rfl (by decide) (hv.shifts (by decide) path)

theorem early_three (h : Chart (center z P) (center z Q) 2 3 14 7 3) (hi : i < 18)
    (hv : Value (center z P) (center z (W*Q)) 6 256 i v) : v = 0 := by
  obtain ⟨U,V,path,_,t⟩ := h.forced (by decide +kernel) (by decide : Nat.Coprime 9 2) rfl
  obtain ⟨_,_,hc⟩ := path.carry
  exact hc.early hv (by decide) t.ap t.bp t.first t.second
    (d := 0) (by simp) (by omega) (by decide)

theorem early_five (h : Chart (center z P) (center z Q) 2 3 16 8 5) (hi : i < 18)
    (hv : Value (center z P) (center z (W*Q)) 10 256 i v) : v = 0 := by
  obtain ⟨U,V,path,_,t⟩ := h.forced (by decide +kernel) (by decide : Nat.Coprime 3 1) rfl
  obtain ⟨_,_,hc⟩ := path.carry
  exact hc.early hv (by decide) t.ap t.bp t.first t.second
    (d := 0) (by simp) (by omega) (by decide)

theorem early_four (g : Fork P Q z 4 2 1 14 7 U V H)
    (hw : (GD.unitLeading (col H)).rootMultiplicity w = 3)
    (hi : i < 28+2*j) (hi' : i ≤ 28) (hv : Value U (y K^j*V) 8 512 i v) : v = 0 := by
  by_contra hn
  have hl := width g.tie hv (by decide) hn (l := min j 30) (by omega) (by omega)
  have hh := descend g.tie hv (by decide) (by omega) (n := i-10-2*j) (by omega)
  have hx := g.select hw rfl (by decide) (by decide) (by omega) (by decide) hh
  exact hn (early_three (g.child hw (by decide)) (by omega) hx)

theorem early_six (g : Fork P Q z 6 1 1 16 8 U V H)
    (hw : (GD.unitLeading (col H)).rootMultiplicity w = 5)
    (hi : i < 25+j) (hi' : i ≤ 28) (hv : Value U (y K^j*V) 12 512 i v) : v = 0 := by
  by_contra hn
  have hl := width g.tie hv (by decide) hn (l := min j 30) (by omega) (by omega)
  have hh := descend g.tie hv (by decide) (by omega) (n := i-7-j) (by omega)
  have hx := g.select hw rfl (by decide) (by decide) (by omega) (by decide) hh
  exact hn (early_five (g.child hw (by decide)) (by omega) hx)

theorem late_four (g : Fork P Q z 4 2 1 14 7 U V H)
    (hw : (GD.unitLeading (col H)).rootMultiplicity w = 3)
    (hv : Value U (y K^0*V) 8 512 28 0) : False := by
  have hh := descend g.tie hv (by decide) (by decide) (n := 18) rfl
  have hx := g.select hw rfl (by decide) (by decide) (by decide) (by decide) hh
  rw [pow_zero,one_mul] at hx
  exact triple (g.child hw (by decide)) hx

theorem late_six (g : Fork P Q z 6 1 1 16 8 U V H)
    (hw : (GD.unitLeading (col H)).rootMultiplicity w = 5)
    (hv : Value U (y K^0*V) 12 512 25 0) : False := by
  have hh := descend g.tie hv (by decide) (by decide) (n := 18) rfl
  have hx := g.select hw rfl (by decide) (by decide) (by decide) (by decide) hh
  rw [pow_zero,one_mul] at hx
  exact TwoSixteen.five (g.child hw (by decide)) hx (by decide)

end J2.ThreeNinetyEight.TwentyTwo
