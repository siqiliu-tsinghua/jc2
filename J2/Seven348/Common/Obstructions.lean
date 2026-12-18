module

public import J2.Seven348.Input
public import J2.DoubleSeven.Exterior

/-! # The only two possible outward secondary faces -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Common
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R U V W Z : Plane K} {f : K[X]} {z J : K}
    {m k l n a b d i j E F N p q : ℕ} {I H : Fin n → ℕ} {M : ℕ → K[X]} {c : ℤ} {w : Weight}
variable {a₀ b₀ r : ℕ} {L : ℤ}

theorem guides (h : Pair P Q R f J) :
    Guides P 8 Q 12 12 ∧ OuterOrders P 48 8 := by
  have hu := h.leftRoot
  exact h.outer_orders (z := 0) (by decide) (by decide) (by decide) (by omega) (by omega)

theorem obstruction (h : Pair P Q R f J) (ha : 0 < a₀) (hab : a₀ < b₀)
    (hc : a₀.Coprime b₀) (ht : Top (dir b₀ a₀) P L)
    (hL : (b₀:ℤ)*8 < L) (hd : (faceCol (dir b₀ a₀) L P).natDegree = k)
    (hz : (faceCol (dir b₀ a₀) L P).rootMultiplicity 0 < k) :
    ∃ r : ℕ, 0 < r ∧ 8*r < k ∧ (8*(b₀+r) ≤ k ∧
      (faceCol (dir b₀ a₀) L P).rootMultiplicity 0 = 8*r ∨ 8*(b₀*r) ≤ k) ∧
      (L-b₀*8) ∣ (b₀*3-(a₀:ℤ))*(8*r) := by
  let A := faceCol (dir b₀ a₀) L P
  have hx : 0 < dir (b₀:ℤ) a₀ 0 := by simp; omega
  have hy : 0 < dir (b₀:ℤ) a₀ 1 := by simpa
  have hn : A ≠ 0 := ht.faceCol_ne hx.ne'
  have hg : Gaps b₀ A := reduced_gaps hc (by decide : (0:ℤ) < 1) (by simp) (by simp)
  have ho (z : K) : 8 ∣ A.rootMultiplicity z := (guides h).2.orders hy hx.ne' hL ht z
  have hlt (z : K) : A.rootMultiplicity z < k := by
    by_cases he : z = 0
    · rwa [he]
    have hh := hg.order_bound he
    rw [hd] at hh
    have := Nat.mul_le_mul_right (A.rootMultiplicity z) (by omega : 2 ≤ b₀)
    omega
  obtain ⟨z,he,hdiv⟩ := outer_face_pole (c := 3) h.equation h.jn rfl hx
    (by rw [dir_zero,dir_one]; omega) hL ht (by omega) (fun z => by rw [hd]; exact (hlt z).ne)
  obtain ⟨r,hr⟩ := ho z
  change 0 < A.rootMultiplicity z at he
  have hl := hlt z
  rw [hr] at he hl
  refine ⟨r,by omega,hl,?_,?_⟩
  · by_cases he : z = 0
    · subst z
      obtain ⟨t,_,hpos,hu⟩ := hg.order_at_zero hn (by rw [hd]; exact hz)
      have hv := Nat.mul_le_mul_left b₀ (Nat.le_of_dvd hpos (ho t))
      rw [hd,hr] at hu
      exact .inl ⟨by omega,hr⟩
    right
    have hu := hg.order_bound he
    rw [hd,hr,mul_left_comm] at hu
    exact hu
  change L - (b₀:ℤ)*↑(8:ℕ) ∣ (b₀*↑(3:ℕ)-(a₀:ℤ))*↑(A.rootMultiplicity z) at hdiv
  rw [hr] at hdiv
  push_cast at hdiv
  exact hdiv

set_option synthInstance.maxSize 256 in
set_option maxHeartbeats 700000 in
private theorem later_cases (ha : 0 < i) (hb : p*i < j)
    (hp : 1 ≤ p) (he : 8*p+k = 48) (hc : Nat.Coprime i j)
    (hr : 0 < r) (hu : 8*r < k) (hv : 8*(j+r) ≤ k ∨ 8*(j*r) ≤ k)
    (hd : (i:ℤ)*k ∣ (j*3-(i:ℤ))*(8*r)) :
    p ≤ 2 ∧ i = 1 ∧ j = p+1 := by
  have ht : ∀ n : Fin 6, ∀ a : Fin 5, ∀ b : Fin 6, ∀ s : Fin 5,
      0 < a.val → 0 < n.val → n.val*a.val < b.val → 0 < s.val →
      8*(b.val+s.val) ≤ 48-8*n.val ∨ 8*(b.val*s.val) ≤ 48-8*n.val →
      (a.val:ℤ)*↑(48-8*n.val:ℕ) ∣ (b.val*3-(a.val:ℤ))*(8*s.val) →
      Nat.Coprime a.val b.val →
      n.val ≤ 2 ∧ a.val = 1 ∧ b.val = n.val+1 := by decide +kernel
  have := Nat.le_mul_of_pos_right j hr
  have := Nat.le_mul_of_pos_left i hp
  rw [show k = 48-8*p by omega] at hv hd
  exact ht ⟨p,by omega⟩ ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨r,by omega⟩ ha hp hb hr hv hd hc

theorem next_split (h : Pair P Q R f J) (hp : 1 ≤ p)
    (he : 8*p+k = 48) (ht : Top (dir p 1) P 48)
    (ho : (faceCol (dir p 1) 48 P).rootMultiplicity 0 = k)
    (hu : ¬ Bound (axis 0) P 8) :
    p ≤ 2 ∧ Top (dir (p+1) 1) P 56 ∧
    (faceCol (dir (p+1) 1) 56 P).natDegree = k ∧
    (faceCol (dir (p+1) 1) 56 P).rootMultiplicity 0 < k := by
  obtain ⟨v,L,hy,hx,hl,ht',hd,hz⟩ :=
    next_from_integral hp (m := 48) ht ho he hu
  have hx' : v 1 < v 0 := (le_mul_of_one_le_left hy.le (by omega)).trans_lt hx
  obtain ⟨i,j,hi,hij,hc,hw,ht'',hf⟩ := DoubleSeven.primitive ht' hy hx' hl
  rw [hf] at hd hz
  obtain ⟨r,hr,hu,hv,hdiv⟩ := obstruction h hi hij hc ht''
    (by push_cast; exact lt_add_of_pos_right _ (mul_pos (by omega) (by omega))) hd hz
  push_cast at hdiv
  rw [add_sub_cancel_left] at hdiv
  obtain ⟨hl,rfl,rfl⟩ := later_cases hi (hw p hx) hp he hc hr hu (hv.imp_left And.left) hdiv
  have e : (↑(p+1:ℕ):ℤ)*↑(8:ℕ)+↑(1:ℕ)*k = 56 := by omega
  rw [e,Nat.cast_add,Nat.cast_one] at ht'' hd hz
  exact ⟨hl,ht'',hd,hz⟩

end J2.Seven348.Common
