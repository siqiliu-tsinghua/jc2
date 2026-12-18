module

public import J2.Cubic90.Nodes
public import J2.MomentOrder.Group

/-! # A sharp Hankel coefficient from three or four isolated residues -/

@[expose] public section
noncomputable section
namespace J2.Cubic90
open Polynomial Residue Poles
open scoped Classical

open Minors Hankel Small360
variable {K : Type*} [Field K] {P Q R H U V W G T : Plane K}
    {f g L A B D : K[X]} {p : K → K[X]} {w : K → ℕ} {s : Finset K}
    {z u v J t α β : K} {a b i j k m n d l : ℕ} {M : ℕ → K[X]}

abbrev Data90 (P Q R : Plane K) (f : K[X]) (J : K) := Data 2 3 30 7 30 13 P Q R f J

structure Sites (P Q : Plane K) (s : Finset K) (w : K → ℕ) (b : ℕ) : Prop where
  top : b ≤ 40
  step : ∀ z ∈ s, w z ≤ b
  proper : ∀ z ∈ s, 0 < (border P).rootMultiplicity z ∧ (border P).rootMultiplicity z < 60
  quiet : ∀ {z : K} {G : Plane K} {i : ℕ} {v : K}, z ∉ s → i ≤ b →
    0 < (border P).rootMultiplicity z →
    Value (center z P) (center z (G*Q)) ((border P).rootMultiplicity z) 512 i v → v = 0
  atSite : ∀ z ∈ s, ∃ p : K[X], p.eval 0 = z ∧
    Cell P Q z ((border P).rootMultiplicity z) p (w z) b

namespace Sites
variable (h : Sites P Q s w b)
    (hp : ∀ z ∈ s, (p z).eval 0 = z ∧ Cell P Q z ((border P).rootMultiplicity z) (p z) (w z) b)
include h hp

theorem cell {r q : ↥s} (hz : z ∈ s) (hi : 2*i ≤ w r.val+w q.val)
    (hv : Value (center z P) (center z (tests p s r*tests p s q*Q))
      ((border P).rootMultiplicity z) 512 i v) :
    v ≠ 0 ↔ 2*i = w r.val+w q.val ∧ r = q ∧ z = r.val := by
  obtain ⟨hi',hj,ht,he⟩ := compare h.step hz r q hi
  have h₀ := fun t ht => (hp t ht).1
  exact ((hp z hz).2 hj hi' ((depth_at h₀ hz r).mul (depth_at h₀ hz q)) hv ht).trans he

variable [IsAlgClosed K]

theorem diagonal (r q : ↥s) (g : K[X])
    (ht : Read P (tests p s r*tests p s q*Q) P 60 512 g) (i : ℕ)
    (hi : 2*i ≤ w r.val+w q.val) :
    g.coeff i ≠ 0 ↔ 2*i = w r.val+w q.val ∧ r = q := by
  obtain ⟨S,hs,rfl⟩ := ht
  rw [slice_coeff]
  have hi' := (compare h.step r.property r q hi).1
  obtain ⟨hr,hr'⟩ := h.proper r.val r.property
  have hv := hs.select_local rfl hr hr' (i := i) (by have := h.top; omega)
  have hy : Value (center r.val P) (center r.val (tests p s r*tests p s q*Q))
      ((border P).rootMultiplicity r.val) 512 i (entry S i (60-1)) := by
    apply hv
    intro t k v hn hk he hx
    subst k
    by_cases hm : t ∈ s
    · by_contra h₀
      exact hn ((h.cell hp hm hi hx).mp h₀).2.2
    exact h.quiet hm hi' hk hx
  exact (h.cell hp r.property hi hy).trans (by simp)

omit hp in
theorem sharp (ht : Minors.Table P Q P 60 512 d M)
    (hd : s.card = d+1) (hn : ∑ z ∈ s, w z = n) :
    Sharp (principal M (d+1)).det n := by
  choose! p hp using h.atSite
  let e := Fintype.equivFinOfCardEq (show Fintype.card ↥s = d+1 by rw [Fintype.card_coe,hd])
  exact ht.diagonal e (tests p s) (low p hd) (free fun z hz => (hp z hz).1)
    (fun z => w z.val) (by rw [Finset.sum_coe_sort,hn]) (h.diagonal hp)

end Sites

variable [CharZero K] [IsAlgClosed K]

theorem exclude_sites (t : Data90 P Q R f J) (h : Sites P Q s w b)
    (hd : s.card = d+1) (hn : ∑ z ∈ s, w z = n)
    (he : n+j = (d+1)*403+((∑ i : Fin (d+1), i.val)+(∑ i : Fin (d+1), i.val))*13)
    (hh : (((d:ℤ)+1)*720+j-((d:ℤ)+1)*1080)*60 < ((d:ℤ)+1)*((d:ℤ)+1)*720) :
    False := by
  have ht : Residue.Table P Q R 60 90 13 := t.table
  choose T hT using MomentOrder.moment_table ht (by decide) (by decide)
  have hv := h.sharp (forward_table hT) hd hn
  have hs : Source (invert 13 60 P) (invert 13 90 Q) 720 1080 6 :=
    ht.source t.source (by decide) (by decide) (by decide)
  exact hv.2 (Minors.ceiling ht hT (by decide) (k := 403) (by decide)
    (MomentOrder.ratio_of_source hs) (by decide)
    (I := (Fin.val : Fin (d+1) → ℕ)) (J := Fin.val) (d := d)
    (fun r => by omega) (fun r => by omega) he (by push_cast; exact hh))

end J2.Cubic90
