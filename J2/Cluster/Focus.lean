module

public import J2.GD.Positive.Degree
public import J2.GD.Sieve
public import J2.Local.Unpad
public import J2.Local.Sector

/-!
# The parent column seen from a split

On the chart of slope a/b the old axis is the face of weight (-1,a).
Keep that face before translating to any individual child.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Cluster

variable {K : Type*} [Field K] {P Q H : Plane K} {a b m : ℕ}

def focus (a b m : ℕ) (P : Plane K) :=
  reindex (inward a b) (-((a:ℤ)*m)) 1 P

theorem weight {n : Exponent} (hn : wt (inward a b) n ≤ -((a:ℤ)*m)) :
    wt (dir (-1) a) (idx (-((a:ℤ)*m)-wt (inward a b) n).toNat (n 1)) =
      (a:ℤ)*m-b*n 0 := by
  rw [wt_dir,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr hn),wt_inward]
  ring

theorem parent (hp : Bound (inward a b) P (-((a:ℤ)*m))) (hb : 0 < b) :
    faceCol (dir (-1) a) ((a:ℤ)*m) (focus a b m P) = border P := by
  rw [faceCol,focus,P.as_sum,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [reindex_monomial,face_monomial,weight (hp n hn)]
  by_cases he : n 0 = 0
  · rw [he,Nat.cast_zero,mul_zero,sub_zero,ite_eq_left rfl]
    change profile 1 _ = _
    rw [profile_monomial,idx_right,monomial_pair n,he,pow_zero,one_mul,map_mul,map_pow,
      border_C,border_y]
  · have ht := mul_pos (Nat.cast_pos.mpr hb : 0 < (b:ℤ))
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero he) : 0 < (n 0:ℤ))
    rw [ite_eq_right (by omega),map_zero,monomial_pair,map_mul,map_mul,map_pow,border_x,zero_pow he,
      zero_mul,mul_zero]

theorem top (hp : Bound (inward a b) P (-((a:ℤ)*m))) (hb : 0 < b) (hn : border P ≠ 0) :
    Top (dir (-1) a) (focus a b m P) ((a:ℤ)*m) := by
  constructor
  · intro n hn
    obtain ⟨j,hj,rfl⟩ := reindex_hit hn
    rw [weight (hp j hj)]
    exact sub_le_self _ (by positivity)
  · intro hz
    apply hn
    rw [← parent hp hb,faceCol,hz,map_zero]

variable {r s D c k d e : ℕ} [CharZero K]

theorem source (h : Chart P Q r s D c k) (t : Tie P Q r s k a b)
    (u : Cut r s D c k a b d e) :
    ∃ J : K, J ≠ 0 ∧ localJac (↑(r*d:ℕ)) (↑(s*d:ℕ))
      (focus a b (r*k) P) (focus a b (s*k) Q) = C J*x K^((r+s)*d-e) := by
  obtain ⟨J,hJ,hj⟩ := h.equation
  have h₀ := inward_source t.first t.second hj
  rw [u.external,u.external] at h₀
  have he : -((a:ℤ)*(r*k : ℕ)) + -((a:ℤ)*(s*k : ℕ)) + a +
      b * ↑((r+s)*D-c : ℕ) = ↑((r+s)*d-e : ℕ) := by
    have hn := u.diff h.bound
    rw [inward_zero,inward_one] at hn
    rw [Nat.cast_sub u.bound]
    linear_combination -hn
  rw [he,Int.toNat_natCast] at h₀
  have hb : ((b:ℤ):K) ≠ 0 := Int.cast_ne_zero.mpr (by have := t.bp; omega)
  exact ⟨_,mul_ne_zero hb hJ,h₀⟩

theorem back [IsAlgClosed K] (h : Chart P Q r s D c k) (t : Tie P Q r s k a b)
    (u : Cut r s D c k a b d e) (hH : Split P Q H r s k a b)
    (hm : ∀ z : K, (col H).rootMultiplicity z ≠ k) (z : K) :
    (↑(r*d:ℕ) : ℤ) ∣ e*((border P).rootMultiplicity z:ℤ) := by
  obtain ⟨α,β,hα,hβ,hP,hQ⟩ := hH.powers
  have hn := hH.col_ne t.bp
  have hf : border (focus a b (r*k) P) = Polynomial.C α*col H^r := by
    rw [focus,t.first.border_reindex]
    change col (front P (r*k) a b) = _
    rw [hP,map_mul,col_C,map_pow]
  have hg : border (focus a b (s*k) Q) = Polynomial.C β*col H^s := by
    rw [focus,t.second.border_reindex]
    change col (front Q (s*k) a b) = _
    rw [hQ,map_mul,col_C,map_pow]
  have hf' := mul_ne_zero (Polynomial.C_ne_zero.mpr hα) (pow_ne_zero r hn)
  have hg' := mul_ne_zero (Polynomial.C_ne_zero.mpr hβ) (pow_ne_zero s hn)
  have ht : Tall (focus a b (r*k) P) (↑(r*d:ℕ)) e (Polynomial.C α*col H^r) := by
    refine ⟨Nat.cast_pos.mpr (Nat.mul_pos h.rp u.dp),Nat.cast_pos.mpr u.ep,
      layer_border hf hf' _,?_,?_⟩
    · intro w
      rw [Polynomial.rootMultiplicity_mul hf',Polynomial.rootMultiplicity_C,zero_add,order_pow hn,
        Polynomial.natDegree_C_mul hα,Polynomial.natDegree_pow,hH.degree t.bp]
      exact fun he => hm w (Nat.mul_left_cancel h.rp he)
    · rw [Polynomial.natDegree_C_mul hα,Polynomial.natDegree_pow,hH.degree t.bp,
        Nat.cast_mul,Nat.cast_mul,mul_left_comm (e:ℤ)]
      exact mul_lt_mul_of_pos_left (by exact_mod_cast u.excess h.heavy) (Nat.cast_pos.mpr h.rp)
  obtain ⟨J,hJ,hj⟩ := source h t u
  have hi : (↑((r+s)*d-e : ℕ) : ℤ) = ↑(r*d:ℕ)+↑(s*d:ℕ)-e := by
    rw [Nat.cast_sub u.bound,add_mul,Nat.cast_add]
  have hd := (ht.outer (layer_border hg hg' _) hJ hi hj).2
    (w := dir (-1) a) (by rw [dir_one]; exact Nat.cast_pos.mpr t.ap) (by rw [dir_zero]; decide)
    (by rw [dir_zero]; exact lt_of_lt_of_le (mul_neg_of_neg_of_pos (by decide) ht.pos) (by positivity))
    (top t.first t.bp h.first.ne) z
  rw [parent t.first t.bp] at hd
  exact hd.2

end J2.Cluster
