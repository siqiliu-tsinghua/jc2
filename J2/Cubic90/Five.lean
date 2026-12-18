module

public import J2.Cubic90.Input
public import J2.NinetyNine.EightTerminal
public import J2.Poles.GroupMoments
public import J2.Residue.Select

/-! # The fourteenth local residue at the fivefold daughter -/

@[expose] public section
noncomputable section
namespace J2.Cubic90
open Polynomial Residue Poles
open scoped Classical

open Minors Hankel Small360
variable {K : Type*} [Field K] {P Q R H U V W G T : Plane K}
    {f g L A B D : K[X]} {p : K → K[X]} {w : K → ℕ} {s : Finset K}
    {z u v J t α β : K} {a b i j k m n d l : ℕ} {M : ℕ → K[X]}

open Cluster

theorem unscale {T : K[X]} (hu : u ≠ 0) (hd : T.degree < m) (hc : T.coeff (m-1) = 0)
    (he : A ∣ C u*B-T) :
    ∃ R : K[X], R.degree < m ∧ R.coeff (m-1) = 0 ∧ A ∣ B-R := by
  refine ⟨T*C u⁻¹,by rw [degree_mul_C (inv_ne_zero hu)]; exact hd,by rw [coeff_mul_C,hc,zero_mul],?_⟩
  convert dvd_mul_of_dvd_left he (C u⁻¹) using 1
  rw [sub_mul,mul_right_comm,← map_mul,mul_inv_cancel₀ hu,map_one,one_mul]

variable [CharZero K] [IsAlgClosed K]

theorem five (h : Chart (center z P) (center z Q) 2 3 12 4 5)
    (hg : (border G).eval z ≠ 0)
    (hv : Value (center z P) (center z (G*Q)) 10 160 14 0) : False := by
  obtain ⟨U,V,path,h',t⟩ :=
    h.forced (by decide +kernel) (by decide : Nat.Coprime 7 3) rfl
  have ha := h'.first.column_degree t.ap t.bp t.first
  have hb := h'.second.column_degree t.ap t.bp t.second
  obtain ⟨J,hn,hj⟩ := h'.equation
  have he := t.end_eqn hj (d := 1) rfl (by decide) rfl
  obtain ⟨α,T,hT⟩ := path.carry
  obtain ⟨D,hD,hc,hd⟩ := hT.leading hv (by decide) t.ap t.bp t.first t.second
    (d := 0) (by rw [pow_zero,one_mul]) rfl (by decide) ha
  rw [test_border t.ap t.bp] at hd
  obtain ⟨L,hl,hl',hd⟩ := unscale hg hD (hc.trans (zero_mul _)) hd
  apply NinetyNine.Eight.no_short_bound (m := 5) (l := 3) (by decide) (by decide)
    (by decide) ha hb (J := 3*J) (by simp [hn]) _ _ hd
  · simp only [Nat.cast_ofNat,Nat.cast_one,div_one] at he
    exact (by simpa [initialCol,mul_assoc,mul_left_comm,mul_comm] using he)
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rcases (show i = 9 ∨ 10 ≤ i by omega) with rfl|hle
    · exact hl'
    exact (degree_lt_iff_coeff_zero L 10).mp hl i hle

theorem child (h : Chart U V 2 3 30 7 6) (t : Tie U V 2 3 6 3 1)
    (c : Cut 2 3 30 7 6 3 1 12 4) (sp : Split U V H 2 3 6 3 1)
    (hz : (col H).rootMultiplicity z = 5) (hi : i ≤ 14)
    (hw : AtIndex (focus 3 1 12 U) (G*focus 3 1 18 V) 12 160 i v) :
    Value (center z (focus 3 1 12 U)) (center z (G*focus 3 1 18 V)) 10 160 i v := by
  obtain ⟨B,R,hr,he⟩ := hw
  obtain ⟨hm,hd,⟨α,ha,hp⟩,_⟩ := sp.normalized t
  have hb := hr.border_of_degree (by decide) (hm.pow 2) (by rw [natDegree_pow,hd]) ha hp
  have hl := (GD.unit_order (sp.col_ne t.bp) z).trans hz
  rw [← he]
  apply hr.select_power (show (border B).rootMultiplicity z = 10 by
    rw [hb,order_pow hm.ne_zero,hl]) (by decide) (by decide) (i := i) (by omega : i+2*24 < 160)
    ((h.focus_source t c).multiple G)
  intro w hw hh
  have := Cover.two_orders hm.ne_zero hw
  rw [hb,order_pow hm.ne_zero] at hh ⊢
  rw [hl,hd] at this
  constructor
  · omega
  rw [show (GD.unitLeading (col H)).rootMultiplicity w = 1 by omega]
  omega

end J2.Cubic90
