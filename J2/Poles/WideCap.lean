module

public import J2.Poles.Wide

/-! # Propagating the height bound from the diagonal to the last integral face -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Poles.OuterWitness
open Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P : Plane K}
  {m n E γ p : ℕ} {w : Weight}
  (h : OuterWitness P m E γ) (hn : 4 ≤ n) (hm : m = n*E+E)
include h hn hm

theorem jump (hl : 1 ≤ p) (hu : p < n) (hp : Level (dir p 1) P m)
    (hmono : MonoRow (dir p 1) P m) : Level (dir (p+1) 1) P m := by
  have hh := (hmono.top (dir (p+1) 1)).bound
  rw [wt_idx,Nat.cast_zero,zero_mul,zero_add] at hh
  by_contra he
  obtain ⟨u,t,hu',ht,hb,d,hd,hlt⟩ := hp.next hh he
  let v := blend (dir p 1) (dir (p+1) 1) u t
  have hx : v 0 = u*p+t*(p+1) := by simp [v,blend]
  have hy : v 1 = u+t := by simp [v,blend]
  have hv : 0 < v 1 := by omega
  have hv' : p*v 1 < v 0 := by rw [hx,hy]; linear_combination ht
  have hv'' : v 0 < (p+1)*v 1 := by rw [hx,hy]; linear_combination hu'
  rw [show u*(↑m*dir p 1 1)+t*(↑m*dir (p+1) 1 1) =
      ↑m*v 1 by rw [hy]; simp; ring] at hb hd
  have hf := (h.strip hn hm hv
    ((le_mul_of_one_le_left hv.le (by omega)).trans_lt hv') hu hv''
    (show p ≤ p+1 by omega) (by omega) (by omega) hb (separated hv hv')).resolve_right
    (by rintro ⟨hh',_⟩; omega)
  rw [hf.eq hd,wt_idx,Nat.cast_zero,zero_mul,zero_add] at hlt
  exact lt_irrefl _ hlt

theorem cap_of_mono (hp : Level (dir 1 1) P m) (hmono : MonoRow (dir 1 1) P m) :
    Bound (axis 0) P E := by
  by_contra hb
  have levels (p : ℕ) (hl : 1 ≤ p) (hu : p ≤ n) : Level (dir p 1) P m := by
    induction p,hl using Nat.le_induction with
    | base => simpa
    | succ j hj ih =>
      have hv := ih (by omega)
      rw [Nat.cast_add,Nat.cast_one]
      apply h.jump hn hm hj (by omega) hv
      by_cases ht : j = 1
      · simpa [ht] using hmono
      have hs : Gaps j (faceCol (dir j 1) (m*dir j 1 1) P) := by
        have ht' : (↑(j-1:ℕ):ℤ)*dir j 1 1 < dir j 1 0 := by rw [dir_zero,dir_one,mul_one]; omega
        simpa only [Nat.sub_add_cancel hj] using separated (P := P) (A := m*dir j 1 1)
          (by simp) ht'
      apply (h.strip hn hm (by simp) (by rw [dir_zero,dir_one]; omega)
        (by omega) (by simp) le_rfl (by omega) (by simp) hv hs).resolve_right
      rintro ⟨_,hsharp⟩
      rw [dir_one,mul_one] at hsharp
      have hl' := Nat.mul_le_mul_right E (show j ≤ n by omega)
      have he : (m:ℤ)-↑(m-j*E:ℕ) = E*j := by
        rw [Nat.cast_sub (by omega),Nat.cast_mul,mul_comm (E:ℤ)]; omega
      apply hb
      apply sharp_zero hv hj he
      rwa [Nat.cast_sub (by omega),Nat.cast_mul]
  exact hb (h.toOuterOrders.cap (by omega : 2 ≤ n) hm (levels n (by omega) le_rfl))

end J2.Poles.OuterWitness
