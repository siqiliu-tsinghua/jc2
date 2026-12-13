module

public import J2.Poles.Angle
public import J2.Residue.Unpad

/-!
# Transporting a polynomial multiplier along a branch

Fix the path before choosing the test polynomial. Only the constant
and linear terms of the common translations are singled out. The
remaining polynomial is carried along exactly.
-/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial

variable {K : Type*} [Field K] {P Q U V G T W : Plane K} {z α v : K}
  {r s k c m n i j N L a b d : ℕ}
namespace Residue

def Carry (P Q U V : Plane K) (α : K) (T : Plane K) : Prop :=
  ∀ {G : Plane K} {m N i : ℕ} {v : K}, 0 < m → Value P (G*Q) m N i v →
    Value U (subst (x K) (y K+C α*x K+x K^2*T) G*V) m N i v

end Residue
open Residue

theorem Shifts.carry (path : Shifts r s c k P Q U V) : ∃ α T, Carry P Q U V α T := by
  induction path with
  | refl =>
    refine ⟨0,0,?_⟩
    intro G m N i v _ h
    simpa using h
  | @push U V H a z _ t _ _ _ ih =>
    obtain ⟨α,T,h⟩ := ih
    let S := subst (x K) (shiftY a z) T
    obtain ⟨β,L,he⟩ : ∃ β L, shiftY a z+C α*x K+x K^2*S = y K+C β*x K+x K^2*L := by
      rcases (show 1 ≤ a from t.ap).eq_or_lt with ha|ha
      · exact ⟨z+α,S,by rw [shiftY,← ha,pow_one,map_add]; ring⟩
      exact ⟨α,S+C z*x K^(a-2),by
        rw [shiftY,show x K^a = x K^(a-2)*x K^2 by rw [← pow_add,Nat.sub_add_cancel ha]]
        ring⟩
    refine ⟨β,L,?_⟩
    intro G m N i v hm hv
    have hw := (h hm hv).shift hm t.ap z
    rw [map_mul,subst_subst,subst_x,map_add,map_add,subst_y,map_mul,subst_C,subst_x,
      map_mul,map_pow,subst_x,he] at hw
    exact hw

namespace Residue

def test (a b : ℕ) (z α : K) (T : Plane K) :=
  subst (x K^b) (C z+x K^a*y K+C α*x K^b+x K^(2*b)*T)

theorem Carry.zoomed (h : Carry (center z P) (center z Q) U V α T)
    (hv : Value (center z P) (center z (G*Q)) m N i v) (hm : 0 < m)
    (ha : 0 < a) (hb : 0 < b)
    (hp : Bound (inward a b) U (-((a:ℤ)*m)))
    (hq : Bound (inward a b) V (-((a:ℤ)*n)))
    (ht : test a b z α (zoom a b T) G = x K^d*W)
    (hl : a*m+(a*n+d+L) ≤ b*N) :
    ∃ B R, Piece (reindex (inward a b) (-((a:ℤ)*m)) 1 U)
      (x K^(a*n+d)*(W*reindex (inward a b) (-((a:ℤ)*n)) 1 V)) B R m (a*n+d+L) ∧
      entry R (b*i+a*(m-1)) (m-1) = v := by
  rw [map_mul] at hv
  obtain ⟨_,_,hw,he,hr⟩ := h hm hv
  have hh := hw.zoom hm he ha hb hp hl
  have hx : zoom a b (subst (x K) (y K+C α*x K+x K^2*T) (center z G)) =
      test a b z α (zoom a b T) G := by
    simp only [center,zoom,test,subst_subst,subst_x,subst_y,subst_C,map_add,map_mul,map_pow,← pow_mul]
    rw [mul_comm b 2]
    rw [add_comm _ (C z),← add_assoc,← add_assoc]
  rw [← Nat.cast_mul] at hq
  rw [map_mul,hx,ht,zoom_eq hq,mul_mul_mul_comm,mul_comm (x K^d),← pow_add] at hh
  rw [← Nat.cast_mul (α := ℤ) a n]
  exact ⟨_,_,hh,(entry_zoom a hb _ _ _).trans hr⟩

theorem Carry.descend (h : Carry (center z P) (center z Q) U V α T)
    (hv : Value (center z P) (center z (G*Q)) m N i v) (hm : 0 < m)
    (ha : 0 < a) (hb : 0 < b)
    (hp : Bound (inward a b) U (-((a:ℤ)*m)))
    (hq : Bound (inward a b) V (-((a:ℤ)*n)))
    (ht : test a b z α (zoom a b T) G = x K^d*W)
    (hi : b*i+a*(m-1) = j+(a*n+d)) (hl : a*m+(a*n+d+L) ≤ b*N) :
    ∃ B R, Piece (reindex (inward a b) (-((a:ℤ)*m)) 1 U)
      (W*reindex (inward a b) (-((a:ℤ)*n)) 1 V) B R m L ∧ entry R j (m-1) = v := by
  obtain ⟨B,R,hh,hr⟩ := h.zoomed hv hm ha hb hp hq ht hl
  obtain ⟨S,hw,he⟩ := hh.unpad
  rw [he,hi,entry_pad] at hr
  exact ⟨_,S,hw,hr⟩

theorem Carry.early (h : Carry (center z P) (center z Q) U V α T)
    (hv : Value (center z P) (center z (G*Q)) m N i v) (hm : 0 < m)
    (ha : 0 < a) (hb : 0 < b)
    (hp : Bound (inward a b) U (-((a:ℤ)*m)))
    (hq : Bound (inward a b) V (-((a:ℤ)*n)))
    (ht : x K^d ∣ test a b z α (zoom a b T) G)
    (hi : b*i+a*(m-1) < a*n+d) (hl : a*m+(a*n+d+0) ≤ b*N) : v = 0 := by
  obtain ⟨W,ht⟩ := ht
  obtain ⟨B,R,hh,hr⟩ := h.zoomed hv hm ha hb hp hq ht hl
  rw [← hr]
  exact hh.cancel hi (dvd_mul_of_dvd_left (pow_dvd_pow _ hi) _)

theorem Carry.leading (h : Carry (center z P) (center z Q) U V α T)
    (hv : Value (center z P) (center z (G*Q)) m N i v) (hm : 0 < m)
    (ha : 0 < a) (hb : 0 < b)
    (hp : Bound (inward a b) U (-((a:ℤ)*m)))
    (hq : Bound (inward a b) V (-((a:ℤ)*n)))
    (ht : test a b z α (zoom a b T) G = x K^d*W)
    (hi : b*i+a*(m-1) = a*n+d) (hl : a*m+(a*n+d+1) ≤ b*N)
    (hd : (initialCol U a b m).natDegree = m) :
    ∃ R : Polynomial K, R.degree < m ∧ R.coeff (m-1) = v*(initialCol U a b m).coeff m ∧
      initialCol U a b m ∣ border W*initialCol V a b n - R := by
  obtain ⟨B,R,hh,hr⟩ := h.descend hv hm ha hb hp hq ht (hi.trans (zero_add _).symm) hl
  have hn : initialCol U a b m ≠ 0 := fun hz => by rw [hz,Polynomial.natDegree_zero] at hd; omega
  obtain ⟨A,u,hu,_,hA,he,hdiv⟩ := hh.lead_coeff (by decide) hd hn
    (by rw [mul_zero,sub_zero,pow_zero,one_mul] : _-_*0 = x K^0*(W*reindex _ _ _ V))
  rw [map_mul] at hdiv
  exact ⟨A,hA,by rw [he,hr,hu]; rfl,hdiv⟩

end Residue
end J2
