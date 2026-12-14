module

public import J2.Pivot.Lift

/-! # Summing the contributions of distinct residue classes -/

@[expose] public section
noncomputable section
namespace J2.Pivot
open Polynomial

open scoped Classical
variable {K L : Type*} [Field K] [Field L]
namespace Point
variable {h : Point K L} {P Q : Polynomial h.O} {F G : Polynomial L} {f g : Polynomial K}
    {s t : Multiset L} {a b : K} {u v : L}

theorem union_le (hu : s ≤ F.roots) (hv : t ≤ F.roots) (hd : ∀ z ∈ s, z ∉ t) :
    s+t ≤ F.roots := by
  apply Multiset.le_iff_count.mpr
  intro z
  rw [Multiset.count_add]
  by_cases hz : z ∈ s
  · rw [Multiset.count_eq_zero_of_notMem (hd z hz),add_zero]
    exact Multiset.le_iff_count.mp hu z
  rw [Multiset.count_eq_zero_of_notMem hz,zero_add]
  exact Multiset.le_iff_count.mp hv z

theorem weights_sum (h : Point K L) (s t : Multiset L) (G : Polynomial L) :
    h.weight (s+t) G = h.weight s G * h.weight t G := by
  rw [weight,weight,weight,Multiset.map_add,Multiset.prod_add]

theorem weights_const (h : Point K L) (s : Multiset L) (G : Polynomial L)
    (w : h.O.ValueGroup) (hw : ∀ z ∈ s, h.ν (G.eval z) = w) :
    h.weight s G = w^s.card := by
  rw [weight,Multiset.map_congr rfl (g := fun _ => w) hw,Multiset.map_const',
    Multiset.prod_replicate]

theorem weights_lower (h : Point K L) (s : Multiset L) (G : Polynomial L)
    (w : h.O.ValueGroup) (hw : ∀ z ∈ s, w ≤ h.ν (G.eval z)) :
    w^s.card ≤ h.weight s G := by
  induction s using Multiset.induction_on with
  | empty => simp [weight]
  | @cons z s ih =>
    rw [Multiset.card_cons,pow_succ',weight,Multiset.map_cons,Multiset.prod_cons]
    exact mul_le_mul' (hw z (Multiset.mem_cons_self ..))
      (ih fun y hy => hw y (Multiset.mem_cons_of_mem hy))

def pieces (h : Point K L) (F : Polynomial L) (S : Finset K) : Multiset L :=
  ∑ a ∈ S, h.block a F.roots

variable {S : Finset K}

theorem mem_pieces : u ∈ h.pieces F S ↔ u ∈ F.roots ∧ ∃ a ∈ S, h.Close a u := by
  induction S using Finset.induction_on with
  | empty => simp [pieces]
  | @insert a S ha ih =>
    rw [pieces,Finset.sum_insert ha,Multiset.mem_add,mem_block]
    rw [pieces] at ih
    rw [ih,Finset.exists_mem_insert]
    tauto

theorem pieces_le (h : Point K L) (F : Polynomial L) (S : Finset K) :
    h.pieces F S ≤ F.roots := by
  induction S using Finset.induction_on with
  | empty => simp [pieces]
  | @insert a S ha ih =>
    rw [pieces,Finset.sum_insert ha]
    refine union_le (Multiset.filter_le _ _) ih ?_
    intro z hz ht
    obtain ⟨b,hb,hb'⟩ := (mem_pieces.mp ht).2
    exact ha (((mem_block.mp hz).2.unique hb').symm ▸ hb)

theorem Lift.pieces_count [IsAlgClosed L] (hp : h.Lift F f) (hf : f ≠ 0) (S : Finset K) :
    (h.pieces F S).card = ∑ a ∈ S, f.rootMultiplicity a := by
  induction S using Finset.induction_on with
  | empty => simp [pieces]
  | @insert a S ha ih =>
    rw [pieces] at ih ⊢
    rw [Finset.sum_insert ha,Finset.sum_insert ha,Multiset.card_add,hp.count hf,ih]

theorem count_all [IsAlgClosed K] (f : Polynomial K) :
    ∑ a ∈ f.roots.toFinset, f.rootMultiplicity a = f.natDegree := by
  have hh := Finset.sum_multiset_map_count f.roots (fun _ => (1:ℕ))
  simpa [count_roots,Multiset.map_const',Multiset.sum_replicate,
    (IsAlgClosed.splits f).natDegree_eq_card_roots] using hh.symm

def part (h : Point K L) (F : Polynomial L) (f : Polynomial K) :=
  h.pieces F f.roots.toFinset

theorem Lift.part_count [IsAlgClosed L] [IsAlgClosed K] (hp : h.Lift F f) (hf : f ≠ 0) :
    (h.part F f).card = f.natDegree := by rw [part,hp.pieces_count hf,count_all]

theorem mem_part (hf : f ≠ 0) :
    u ∈ h.part F f ↔ u ∈ F.roots ∧ ∃ a : K, f.eval a = 0 ∧ h.Close a u := by
  simp only [part,mem_pieces,Multiset.mem_toFinset,mem_roots hf,IsRoot]

end Point

end J2.Pivot
