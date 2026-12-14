module

public import J2.Residue.UnitLeading
public import J2.Residue.Two

/-! # Conjugate centers in the next chart of a weighted power quotient -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue

variable {K : Type*} [Field K] {P Q G : Plane K} {a b m n i N p u E F j l M : ℕ} {z t : K}

theorem Bound.focus_character_of_dvd (h : Bound (inward a b) P (-((a:ℤ)*m)))
    (hb : 0 < b) (hu : b ∣ a+u) (hm : b ∣ a*m+E) :
    Cover.Character u b E (Cluster.focus a b m P) := by
  have hg : Grid (Cluster.focus a b m P) a b (-((a:ℤ)*m)) := by
    simpa only [Cluster.focus,centerFace,map_zero,add_zero,subst_id,AlgHom.id_apply,
      Nat.mul_zero,mul_zero,zero_sub,mul_one] using! (grid_one P).zero_child h
  exact hg.character hb hu (by rw [← neg_add',dvd_neg]; exact_mod_cast hm)

theorem Residue.AtIndex.conjugate_zero [CharZero K] (h : AtIndex P Q (m+m) N i 0)
    (hm : 0 < m) (hi : i < N) (ht : t ≠ 0) (hz : z ≠ 0)
    (hp : border P = C t*((X-C z)^m*(X-C (-z))^m))
    (hP : Cover.Character 1 2 E P) (hQ : Cover.Character 1 2 F Q)
    (he : E+i ≡ F+1 [MOD 2]) : Vanishes (center z P) (center z Q) m N i := by
  obtain ⟨v,w,hv,hw,hs⟩ := h.split hm hm hi ht (neg_ne_self.mpr hz).symm hp
  have ht := Cover.agree hP hQ (by decide) (a := 1) (by decide) he hm hi hz (neg_sq z) hv hw
  have hv' : v = 0 := by linear_combination (ht-hs)/2
  rwa [Vanishes,← hv']

theorem Residue.Value.next_weight (h : Value P (G*Q^p) m N i t)
    (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hp : Bound (inward a b) P (-((a:ℤ)*m))) (hq : Bound (inward a b) Q (-((a:ℤ)*n)))
    (hg : Bound (inward a b) G (-((a:ℤ)*l)))
    (hj : j+a*(l+p*n) = b*i+a*(m-1)) (hn : a*m+(a*(l+p*n)+M) ≤ b*N) :
    AtIndex (Cluster.focus a b m P) (Cluster.focus a b l G*(Cluster.focus a b n Q)^p) m M j t ∧
    (b ∣ a+u → b ∣ a*(l+p*n)+F →
      Cover.Character u b F (Cluster.focus a b l G*(Cluster.focus a b n Q)^p)) := by
  have hu := (hg.initial_mul (hq.inward_power p)).1
  have ht : Cluster.focus a b (l+p*n) (G*Q^p) =
      Cluster.focus a b l G*(Cluster.focus a b n Q)^p := by
    unfold Cluster.focus
    rw [Nat.cast_add,mul_add,neg_add,hg.reindex_mul (hq.inward_power p),Nat.cast_mul,
      show -((a:ℤ)*(p*n)) = (p:ℤ)*(-((a:ℤ)*n)) by ring,hq.reindex_pow]
  rw [← ht]
  exact ⟨h.next hm ha hb hp hu hj hn,hu.focus_character_of_dvd hb⟩

end J2
