module

public import J2.Cubic90.Matrix
public import J2.Cover.Full
public import J2.Opposite.Count
public import J2.Path.Apply
public import J2.CommonRow.Descendants

/-! # The cubic orbit and its remaining simple or triple neighbours -/

@[expose] public section
noncomputable section
namespace J2.Cubic90
open Polynomial Residue Poles
open scoped Classical

open Minors Hankel Small360
variable {K : Type*} [Field K] {P Q R H U V W G T : Plane K}
    {f g L A B D : K[X]} {p : K → K[X]} {w : K → ℕ} {s : Finset K}
    {z u v J t α β : K} {a b i j k m n d l : ℕ} {M : ℕ → K[X]}

structure Orbit (f : K[X]) (s : Finset K) (k : ℕ) : Prop where
  card : s.card = 3
  nz : 0 ∉ s
  order : ∀ z ∈ s, f.rootMultiplicity z = k
  origin : f.rootMultiplicity 0 = 3
  light : ∀ z, z ≠ 0 → z ∉ s → f.rootMultiplicity z ≤ 9-k

variable [CharZero K] [IsAlgClosed K]

theorem orbit (h : Branch P Q H z 120 2 3 90 30 10 3 30 7 k) (hk : k = 6 ∨ k = 8) :
    ∃ s, Orbit (GD.unitLeading (col H)) s k := by
  let S := (X^3-C (z^10)).roots.toFinset
  have hn := pow_ne_zero 10 h.root_ne
  have hm (x : K) : x ∈ S ↔ x^3 = z^10 := by
    simp only [S,Multiset.mem_toFinset,mem_roots (X_pow_sub_C_ne_zero (by decide : 0 < 3) (z^10)),
      IsRoot,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero]
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have ht := h.column_positions ho
  have hd : L.natDegree = 9 := by
    have hl : ((Sieve.Edge.mk 90 30 10 3 30 7 k).corners 2 3).all
        (fun t => t.2.sum == 9) = true := by
      rcases hk with rfl|rfl <;> decide +kernel
    have he := List.all_eq_true.mp hl _ (h.corners ho hz)
    simpa only [Opposite.masses_total,beq_iff_eq] using he
  refine ⟨S,fiber_card (by decide) hn,by simp [hm,hn.symm],?_,?_,?_⟩
  · intro t hw
    have he := (hm _).mp hw
    have hw' : t ≠ 0 := by rintro rfl; simp [hn.symm] at he
    rw [ht.order hw',he,hz]
  · rw [ht.order_zero,hd]
  intro t hw he
  rw [ht.order hw]
  have := Cover.two_orders ht.ne (mt (hm t).mpr he)
  omega

theorem light (h : Data90 P Q R f J) (hm : f.rootMultiplicity z ≤ l)
    (hp : 0 < (border P).rootMultiplicity z) (hl : l = 3 ∧ i ≤ 35 ∨ l = 1 ∧ i ≤ 40)
    (hv : Value (center z P) (center z (G*Q)) ((border P).rootMultiplicity z) 512 i v) :
    v = 0 := by
  rw [map_mul] at hv
  have hk : (border P).rootMultiplicity z ≤ 2*l := by
    rw [h.first,order_pow h.monic.ne_zero]; omega
  rcases hl with ⟨rfl,hi⟩|⟨rfl,hi⟩
  · exact MomentOrder.light (h.source.centered z).single (l := 6) (by omega)
      (by decide) (by omega) hp hk hv
  exact MomentOrder.light (h.source.centered z).single (l := 2) (by omega)
    (by decide) (by omega) hp hk hv

end J2.Cubic90
