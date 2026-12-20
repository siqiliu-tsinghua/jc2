module

public import J2.FourHundred.AxisSum
public import J2.Poles.EndForm
import J2.FourHundred.AxisJet

/-! # Reading a missing residue and testing it at the sevenfold end -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.Axis
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {z J v : K}
    {f p q : K[X]} {m n i j N a b : ℕ}

def Gap (m : ℕ) (p q : K[X]) : Prop :=
  ∃ R : K[X], R.degree < m ∧ R.coeff (m-1) = 0 ∧ p ∣ q-R

theorem gap_of_unit {t : K} (ht : t ≠ 0)
    (hd : f.degree < m) (hc : f.coeff (m-1) = 0) (he : p ∣ C t*q-f) :
    Gap m p q := by
  refine ⟨C t⁻¹*f,by rwa [degree_C_mul (inv_ne_zero ht)],
    by rw [coeff_C_mul,hc,mul_zero],?_⟩
  simpa only [mul_sub,← mul_assoc,← map_mul,inv_mul_cancel₀ ht,map_one,one_mul] using
    dvd_mul_of_dvd_right he (C t⁻¹)

theorem zoom_row (h : Bound (inward a b) P (-((a:ℤ)*m))) :
    zoom a b P = x K^(a*m)*Cluster.focus a b m P := by
  rw [← Nat.cast_mul] at h
  simpa only [Cluster.focus,Nat.cast_mul] using zoom_eq h

theorem earlier {d : ℕ} (hv : Value P (G*Q) m N i v)
    (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hp : Bound (inward a b) P (-((a:ℤ)*m)))
    (hq : Bound (inward a b) Q (-((a:ℤ)*n)))
    (ht : x K^d ∣ zoom a b G)
    (hi : b*i+a*(m-1) < a*n+d) (hl : a*m+(a*n+d) ≤ b*N) : v = 0 := by
  by_contra hn
  refine hi.not_ge (hv.zoom_min hn hm ha hb hp ?_ hl)
  rw [map_mul,zoom_row hq,pow_add,mul_comm (x K^(a*n))]
  exact mul_dvd_mul ht (dvd_mul_right _ _)

theorem read {d : ℕ} {W : Plane K} {t : K} (hv : Value P (G*Q) m N i 0)
    (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hp : Bound (inward a b) P (-((a:ℤ)*m)))
    (hq : Bound (inward a b) Q (-((a:ℤ)*n)))
    (ht : zoom a b G = x K^d*W) (hw : border W = C t) (hn : t ≠ 0)
    (hi : b*i+a*(m-1) = a*n+d) (hl : a*m+(a*n+d+1) ≤ b*N)
    (hd : (initialCol P a b m).natDegree = m) :
    Gap m (initialCol P a b m) (initialCol Q a b n) := by
  have he : zoom a b (G*Q) = x K^(a*n+d)*(W*Cluster.focus a b n Q) := by
    rw [map_mul,ht,zoom_row hq,pow_add]
    ring
  have h := hv.zoom_to hm ha hb hp he (j := 0) (by rw [hi,zero_add]) hl
  obtain ⟨A,hA,hc,hdiv⟩ := h.read_zero (by decide) hm hd
  rw [zero_mul] at hc
  rw [map_mul,hw] at hdiv
  exact gap_of_unit hn hA hc hdiv

theorem no_gap [CharZero K] [IsAlgClosed K] (h : EndForm 3 5 7 5 p q z J) (hn : J ≠ 0)
    (ht : Gap 21 p q) : False := by
  obtain ⟨A,hA,hc,hdiv⟩ := ht
  obtain ⟨f,g,hh⟩ := h.compress hn (by decide) (by decide) (by decide) (q := 11) rfl
  obtain ⟨l,hl,hl'⟩ := GD.jet_truncate 2 hh.rp (by decide : 0 < 3+1) hh.jet.base
  have hv := hh.jet_nonzero (m := 4) (n := 7) (by decide) (by decide) rfl (by decide)
    (by decide) (by decide : Nat.Prime 23) (by decide) (by decide) (by decide) hl hl' AxisJet.test
  exact hv (hh.missing (p := 1) (j := 1) (d := 3) (w := 0) (by decide) (by decide)
    (by decide) rfl rfl hA hc (by simpa using hdiv) hl)

end J2.FourHundred.Axis
