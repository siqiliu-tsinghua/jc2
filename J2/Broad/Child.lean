module

public import J2.Broad.Resolve

/-! # The degree equation after the split of the outer triple -/

@[expose] public section
noncomputable section
namespace J2.Broad
open Polynomial Residue CommonRow Cluster

variable {K : Type*} [Field K] {P Q U V T W H : Plane K}
    {f g p q : K[X]} {z J u L v c : K} {i j k d e n a b m : ℕ}
    {F : ℕ → Plane K → Plane K → Plane K}

variable [CharZero K] [IsAlgClosed K]

omit [CharZero K] in
theorem simple_root (hf : f ≠ 0) (hd : f.natDegree = 3)
    (hm : ∀ z : K, f.rootMultiplicity z ≠ 3) :
    ∃ z : K, f.rootMultiplicity z = 1 := by
  classical
  by_contra! hn
  have he : 2 ∣ f.natDegree := by
    rw [← GD.degree_sum]
    apply Finset.dvd_sum
    intro z hz
    have := order_le_degree f z
    have := hn z
    have := hm z
    have := (GD.root_mem hf).mp hz
    omega
  omega

/-- At a genuine split the source is constant on the first column.
This is enough for the degree identity even if the error first appears
at exactly the source index. -/
theorem child_law {p q : K} (h : Expansion 2 3 F) (hd : 0 < d) (he : 0 < e)
    (hf : f ≠ 0) (hg : f.natDegree = 3) (hz : f.rootMultiplicity z = 1)
    (hp : p ≠ 0) (hq : q ≠ 0) (hP : border P = C p*f^2) (hQ : border Q = C q*f^3)
    (hj : First (localJac (↑(2*d:ℕ)) (↑(3*d:ℕ)) P Q) (5*d-e) (C J)) :
    ∃ l g, First (F d P Q) l g ∧ l ≤ 5*d-e ∧
      d*g.natDegree + l*3 = 6*d*3 := by
  have hx := h.leadingJac (by decide) hd
    (by rw [hQ];exact mul_ne_zero (C_ne_zero.mpr hq) (pow_ne_zero _ hf)) hj
  have hn : F d P Q ≠ 0 := fun hz => hx.nonzero (by simp [hz,localJac,radial])
  obtain ⟨l,g,hl⟩ := First.exists_of_ne hn
  have hs : First (localJac (↑(2:ℕ)*↑d) (↑(6*d:ℕ)) P (F d P Q)) (5*d-e)
      (C (2*q*J)*f^3) := by
    convert hx using 1
    rw [hQ,show 2-1 = (1:ℕ) by decide,pow_one,map_mul,map_mul]
    norm_num [map_ofNat]
    ring
  have hh := CommonRow.law (by decide : 0 < 2) hd hp hf (by omega : 0 < f.rootMultiplicity z)
    (by omega) hP hs (by omega) hl
  exact ⟨_,_,hl,hh.bound,by simpa only [hg] using hh.degree⟩

theorem Triple.slope (hc : Triple P Q) (t : Tie P Q 2 3 3 a b)
    (u : Cut 2 3 6 7 3 a b d e) (w : Split P Q H 2 3 3 a b)
    (hm : ∀ z : K, (col H).rootMultiplicity z ≠ 3)
    (h : Expansion 2 3 F) (hi : First (F 6 P Q) i f) (hn : 20 ≤ i) :
    a*4 ≤ b*3 := by
  obtain ⟨J,_,hj⟩ := UnitSource.next (D := 6) (c := 7) (r := 2) (s := 3)
    hc.source (by decide) t u
  obtain ⟨hf,hd,⟨p,hp,hP⟩,⟨q,hq,hQ⟩⟩ := w.normalized t
  obtain ⟨z,hz⟩ := simple_root hf.ne_zero hd
    (fun z => by rw [GD.unit_order (w.col_ne t.bp)]; exact hm z)
  obtain ⟨l,g,hl,hle,he⟩ := child_law h u.dp u.ep hf.ne_zero hd hz hp hq hP hQ hj
  have heq := h.focus (D := 6) (u.weight.symm.trans (add_comm _ _)) t.first t.second
  have h₁ := (hi.compare t.bp heq hl).1
  have h₂ : i*d ≤ 6*l := by
    apply Nat.le_of_mul_le_mul_left _ t.bp
    linear_combination d*h₁ - a*he + l*u.weight
  have ht := (Nat.mul_le_mul_right d hn).trans h₂
  have := u.source
  have := u.weight
  have := u.bound
  omega

end J2.Broad
