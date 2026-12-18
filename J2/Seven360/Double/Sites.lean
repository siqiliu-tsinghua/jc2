module

public import J2.Seven360.Cap
public import J2.Seven360.Pair
public import J2.RationalMinors.Origin
public import J2.Residue.SingleSeries
public import J2.LightRows.Sides

/-! # Horizontal choices and vanishing of the zeroth moment -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Double

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}

abbrev Route (P Q H : Plane K) (z : K) :=
  Routed P Q H z 2 3 100 20 76 20 4 1 4 3 7 ⟨76,4,[]⟩

open Sieve

theorem choices (g : Route P Q H z) (h : Horizontal P Q T 2 3 100 20) (hw : w ≠ 0) :
    (row T).rootMultiplicity w ≤ 8 ∨ (row T).rootMultiplicity w = 12 := by
  by_cases ht : (row T).rootMultiplicity w = 0
  · omega
  have he : (row T).rootMultiplicity 0 = 76 := h.order_zero g.centered
  obtain ⟨_,_,M,B,U,W,D,c,q,path,g',hp,hu⟩ := h.routed
    (by rw [he]; decide : 20 < (row T).rootMultiplicity 0) (lo := 360) (hi := 360)
    (by decide) (by decide)
  have hi : track 2 3 100 20 M B U W D c q path (Opposite.masses (row T)) ∈ afterNine 360 360 := by
    refine List.mem_filter.mpr ⟨g'.remaining_mem hu,?_⟩
    simp only [Track.nine,track,Nat.add_sub_cancel,Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr (nine_excludes g'.centered.toNormal)
  have hs : (afterNine 360 360).all (fun x => !(decide (x.candidate.g = 120 ∧
        x.candidate.shape.r = 2 ∧ x.candidate.shape.s = 3 ∧ x.height = 20 ∧
        x.route.endpoint = 76)) || x.horizontal.all
        (fun i => decide (i+76 ≤ 100 → i ≤ 8 ∨ i = 12))) = true := by
    rw [to360]
    decide +kernel
  have hh := List.all_eq_true.mp hs _ hi
  simp only [track,hp,he] at hh
  simp at hh
  have hx := Cover.two_orders h.ne hw
  rw [he,h.degree] at hx
  exact (hh _ ((Opposite.masses_mem _).mpr
    ⟨w,(GD.root_mem h.ne).mpr (Nat.pos_of_ne_zero ht),rfl⟩)).resolve_left (by omega)

theorem collect (g : Route P Q H z) (h : Face 2 3 4 3 20 U V (GD.unitLeading (col H)) J) :
    ∃ M, Sites 20 U V (GD.unitLeading (col H)) J (group (GD.unitLeading (col H)) 7) M ∧
      z^4 ∈ group (GD.unitLeading (col H)) 7 :=
  (pattern g.toBranch (by omega) rfl).collect h (by decide)

open RationalMinors

theorem vanish (g : Route P Q H z) (h : Horizontal P Q T 2 3 100 20)
    (p : Fraction P Q 40 A R) (ha : A ≠ 0) : slice R 39 = 0 := by
  have hs (t : K) (ht : t ≠ 0) : (row T).rootMultiplicity t ≤ 20 := by
    have := choices g h ht; omega
  have hd := mul_ne_zero ha h.top_orders.1
  obtain ⟨k,hk⟩ := only_denominator h hs p ha
  obtain ⟨U,V,B,W,j,hf,hw,_,hx⟩ := g.toBranch.face_piece
    (h.minimal.horizontal h.left) (by decide) (by decide : 3*4+4 = 2*4+8)
    (by decide : 0 < 96) p
  obtain ⟨M,t,hz⟩ := collect g hf
  have hm := Finset.card_pos.mpr ⟨_,hz⟩
  have he : X^4 ∣ slice W (2*20-1) := by
    refine X_pow_dvd_iff.mpr fun i hi => ?_
    rw [slice_coeff]
    exact t.early (k := 7*(group (GD.unitLeading (col H)) 7).card-1) (by omega)
      (n := 96) (by decide) hi ⟨B,W,hw,rfl⟩
  simp only [expand_one] at hx
  obtain ⟨F,c,_,hF,hW⟩ := hx.polynomial hd hk
  have hdv : X^4 ∣ F := by
    simpa using ((pow_dvd_pow X (by decide : 4 ≤ 96)).trans hW).add (dvd_mul_of_dvd_right he (C c))
  by_contra hn
  have hn' := mul_ne_zero (pow_ne_zero 8 (X_ne_zero (R := K))) hn
  have hu : F ≠ 0 := right_ne_zero_of_mul (hF ▸ hn')
  have hv := natDegree_le_of_dvd hdv hu
  have hw := congrArg natDegree hF
  rw [natDegree_X_pow] at hv
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hn,natDegree_X_pow,natDegree_mul hd hu] at hw
  have ht := h.infinity p ha hn (by decide : 0 < 5) (by decide)
  norm_num at hw ht
  omega

end Double

end J2.Seven360
