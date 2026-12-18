module

public import J2.Cubic90.Origin
public import J2.Cubic90.SixEnd

/-! # The fourth determinant has order 139 and degree at most 136 -/

@[expose] public section
noncomputable section
namespace J2.Cubic90
open Polynomial Residue Poles
open scoped Classical

open Minors Hankel Small360
variable {K : Type*} [Field K] {P Q R H U V W G T : Plane K}
    {f g L A B D : K[X]} {p : K → K[X]} {w : K → ℕ} {s : Finset K}
    {z u v J t α β : K} {a b i j k m n d l : ℕ} {M : ℕ → K[X]}

variable [CharZero K] [IsAlgClosed K]

def height (z : K) : ℕ := if z = 0 then 40 else 33

theorem eight_sites (h : Data90 P Q R f J) (o : Orbit f s 8)
    (h₀ : ∃ p : K[X], p.eval 0 = 0 ∧ Cell P Q 0 6 p 40 40) :
    Sites P Q (insert 0 s) height 40 := by
  refine ⟨by decide,?_,?_,?_,?_⟩
  · intro z _
    unfold height
    split <;> decide
  · intro z hz
    rw [h.first,order_pow h.monic.ne_zero]
    rcases Finset.mem_insert.mp hz with rfl|hz
    · rw [o.origin]; decide
    rw [o.order _ hz]; decide
  · intro z G i v hm hi hk hv
    simp only [Finset.mem_insert,not_or] at hm
    exact light h (l := 1) (o.light _ hm.1 hm.2) hk (.inr ⟨rfl,hi⟩) hv
  intro z hz
  rw [h.first,order_pow h.monic.ne_zero]
  rcases Finset.mem_insert.mp hz with rfl|hz
  · rw [o.origin,height,ite_eq_left rfl]
    exact h₀
  have hn : z ≠ 0 := fun he => o.nz (he ▸ hz)
  rw [o.order _ hz,height,ite_eq_right hn]
  exact eight h (o.order _ hz)

theorem track116 (g : Routed P Q H z 2 3 90 30 90 30 10 3 30 7 8 ⟨90,30,[]⟩) : False := by
  obtain ⟨s,o⟩ := orbit g.toBranch (.inr rfl)
  obtain ⟨a,b,R,J,h⟩ := Cover.full_coordinates g.toBranch (γ := 13) rfl rfl
  have ha : a ≠ 0 := by
    rintro rfl
    exact (h.monic.pow 2).ne_zero (by rw [← h.first,map_zero,zero_mul,map_zero])
  have hb : b ≠ 0 := by
    rintro rfl
    exact (h.monic.pow 3).ne_zero (by rw [← h.second,map_zero,zero_mul,map_zero])
  rw [← reindex_C_mul,← reindex_C_mul] at h
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (o.card.trans_gt (by decide))
  have h₀ := origin h (g.leading_left.bound.C_mul a) (g.leading_right.bound.C_mul b)
    (AxisFour.regular g.minimal.keller ha hb) o.origin (o.order _ hx)
  refine exclude_sites h (eight_sites h o h₀) (d := 3)
    (by rw [Finset.card_insert_of_notMem o.nz,o.card]) (n := 139) ?_
    (j := 1629) (by simp [Fin.sum_univ_succ]) (by decide)
  have he : (∑ z ∈ s, height z) = ∑ _z ∈ s, 33 := by
    apply Finset.sum_congr rfl
    intro z hz
    rw [height,ite_eq_right (fun (he : z = 0) => o.nz (he ▸ hz))]
  rw [Finset.sum_insert o.nz,he]
  simp [o.card,height]

end J2.Cubic90
