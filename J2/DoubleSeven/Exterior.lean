module

public import J2.DoubleSeven.Above
public import J2.Poles.TripleFour
public import J2.Poles.NextDiagonal

/-! # Primitive outward slopes, multiplicities and the negative clock -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S T Z U V : Plane K} {f g p q M : K[X]} {J u z a b c v w : K}
    {i j d n m B k l : ℕ}
variable {W : Weight} {L : ℤ} {a₀ b₀ r : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem primitive (ht : Top W P L) (hy : 0 < W 1) (hx : W 1 < W 0)
    (hl : L = W 0*l+W 1*k) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a.Coprime b ∧
      (∀ p : ℕ, p*W 1 < W 0 → p*a < b) ∧
      Top (dir b a) P ((b:ℤ)*l+a*k) ∧
      faceCol W L P = faceCol (dir b a) ((b:ℤ)*l+a*k) P := by
  obtain ⟨a,b,d,ha,hb,hd,hc,hy',hx'⟩ := reduce_pair hy (hy.trans hx)
  have hw : ∀ e, wt W e = d*wt (dir b a) e := by
    intro e
    rw [wt_pair,wt_dir,hx',hy']
    ring
  have he : L = d*(b*l+a*(k:ℤ)) := by rw [hl,hx',hy']; ring
  rw [hx',hy'] at hx
  refine ⟨a,b,ha,by exact_mod_cast lt_of_mul_lt_mul_left hx hd.le,hc,?_,
    ht.rescale hd hw he,by rw [faceCol,faceCol,rescale_face hd.ne' hw he]⟩
  intro p h
  rw [hy',hx',mul_left_comm] at h
  exact_mod_cast lt_of_mul_lt_mul_left h hd.le

namespace Twin

theorem obstruction (h : Twin P Q R f J) (ha : 0 < a₀) (hab : a₀ < b₀)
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
  have ho (z : K) : 8 ∣ A.rootMultiplicity z := h.guides.2.orders hy hx.ne' hL ht z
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

end Twin

/-- Before the first horizontal displacement, and after the first eight
units of displacement, respectively. The three and four denominators
include all cases in which the zero coefficient of the face vanishes. -/
theorem initial_cases (ha : 0 < i) (hb : i < j)
    (hr : 0 < r) (hu : 8*r < 40) (hv : 8*(j+r) ≤ 40 ∨ 8*(j*r) ≤ 40)
    (hd : (i:ℤ)*40-j*8 ∣ (j*3-(i:ℤ))*(8*r)) :
    (i = 1 ∧ j = 2 ∧ r = 3) ∨ (i = 1 ∧ j = 3) ∨
    (i = 1 ∧ j = 4) ∨ (i = 2 ∧ j = 3) := by
  have ht : ∀ a : Fin 5, ∀ b : Fin 6, ∀ k : Fin 5, 0 < a.val → a.val < b.val →
      0 < k.val → 8*(b.val+k.val) ≤ 40 ∨ 8*(b.val*k.val) ≤ 40 →
      (a.val:ℤ)*40-b.val*8 ∣ (b.val*3-(a.val:ℤ))*(8*k.val) →
      (a.val = 1 ∧ b.val = 2 ∧ k.val = 3) ∨ (a.val = 1 ∧ b.val = 3) ∨
      (a.val = 1 ∧ b.val = 4) ∨ (a.val = 2 ∧ b.val = 3) := by decide +kernel
  have := Nat.le_mul_of_pos_right j hr
  exact ht ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨r,by omega⟩ ha hb hr hv hd

set_option synthInstance.maxSize 256 in
private theorem later_cases {p : ℕ} (ha : 0 < i) (hb : p*i < j)
    (hp : 1 ≤ p) (he : 8*p+k = 40)
    (hr : 0 < r) (hu : 8*r < k) (hv : 8*(j+r) ≤ k ∨ 8*(j*r) ≤ k)
    (hd : (i:ℤ)*k ∣ (j*3-(i:ℤ))*(8*r)) :
    p = 1 ∧ i = 1 ∧ j = 3 := by
  have ht : ∀ n : Fin 5, ∀ a : Fin 4, ∀ b : Fin 5, ∀ s : Fin 4,
      0 < a.val → 0 < n.val → n.val*a.val < b.val → 0 < s.val →
      8*(b.val+s.val) ≤ 40-8*n.val ∨ 8*(b.val*s.val) ≤ 40-8*n.val →
      (a.val:ℤ)*↑(40-8*n.val:ℕ) ∣ (b.val*3-(a.val:ℤ))*(8*s.val) →
      n.val = 1 ∧ a.val = 1 ∧ b.val = 3 := by decide +kernel
  have := Nat.le_mul_of_pos_right j hr
  have := Nat.le_mul_of_pos_left i hp
  rw [show k = 40-8*p by omega] at hv hd
  exact ht ⟨p,by omega⟩ ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨r,by omega⟩ ha hp hb hr hv hd

namespace Twin

theorem uncapped (h : Twin P Q R f J) : ¬ Bound (axis 0) P 8 := by
  intro hp
  obtain ⟨g,o⟩ := h.guides
  exact h.no_cap hp (g.right (by decide) (by decide) o.vertex
    (by decide) hp h.table.monic.bound)

theorem beyond_eight {p : ℕ} (h : Twin P Q R f J) (hp : 1 ≤ p)
    (he : 8*p+k = 40) (ht : Top (dir p 1) P 40)
    (ho : (faceCol (dir p 1) 40 P).rootMultiplicity 0 = k) :
    p = 1 ∧ Top (dir 3 1) P 56 ∧ (faceCol (dir 3 1) 56 P).natDegree = 32 ∧
      ∀ z : K, (faceCol (dir 3 1) 56 P).rootMultiplicity z ≤ 8 := by
  obtain ⟨v,L,hy,hx,hl,ht',hd,hz⟩ :=
    next_from_integral hp (m := 40) ht ho he h.uncapped
  have hx' : v 1 < v 0 := (le_mul_of_one_le_left hy.le (by omega)).trans_lt hx
  obtain ⟨i,j,hi,hij,hc,hw,ht'',hf⟩ := primitive ht' hy hx' hl
  rw [hf] at hd hz
  obtain ⟨r,hr,hu,hv,hdiv⟩ := h.obstruction hi hij hc ht''
    (by push_cast; exact lt_add_of_pos_right _ (mul_pos (by omega) (by omega))) hd hz
  push_cast at hdiv
  rw [add_sub_cancel_left] at hdiv
  obtain ⟨rfl,rfl,rfl⟩ := later_cases hi (hw p hx) hp he hr hu (hv.imp_left And.left) hdiv
  obtain rfl : k = 32 := by omega
  have ht3 : Top (dir 3 1) P 56 := ht''
  have hd3 : (faceCol (dir 3 1) 56 P).natDegree = 32 := hd
  have hz3 : (faceCol (dir 3 1) 56 P).rootMultiplicity 0 < 32 := hz
  have hg : Gaps 3 (faceCol (dir 3 1) 56 P) :=
    reduced_gaps hc (by decide : (0:ℤ) < 1) rfl rfl
  have hn := ht3.faceCol_ne (by decide)
  have hord (t : K) : 8 ∣ (faceCol (dir 3 1) 56 P).rootMultiplicity t :=
    h.guides.2.orders (by decide) (by decide) (by decide) ht3 t
  refine ⟨rfl,ht3,hd3,?_⟩
  intro z
  by_cases he' : z = 0
  · subst z
    obtain ⟨t,_,hh,hs⟩ := hg.order_at_zero hn (by omega)
    have := Nat.le_of_dvd hh (hord t)
    omega
  have := hg.order_bound he'
  have := hord z
  omega

end Twin

end J2.DoubleSeven
