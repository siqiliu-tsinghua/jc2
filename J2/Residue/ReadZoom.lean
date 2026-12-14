module

public import J2.Residue.Two
public import J2.Residue.Short
public import J2.Cluster.Focus

/-! # Reading arbitrary weighted numerators after an inward zoom -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] {P Q W : Plane K}
    {m i j a b n N M : ℕ} {v : K}

theorem Value.zoom_to (h : Value P Q m N i v)
    (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hp : Bound (inward a b) P (-((a:ℤ)*m)))
    (hq : zoom a b Q = x K^n*W)
    (hi : j+n = b*i+a*(m-1)) (hn : a*m+(n+M) ≤ b*N) :
    AtIndex (Cluster.focus a b m P) W m M j v := by
  obtain ⟨B,R,hw,he,hr⟩ := h
  have ht := hw.zoom hm he ha hb hp hn
  rw [hq] at ht
  obtain ⟨S,ht',hs⟩ := ht.unpad
  refine ⟨_,S,ht',?_⟩
  rw [← entry_pad S j (m-1) n,← hs,hi,entry_zoom _ hb,hr]

theorem Value.zoom_min (h : Value P Q m N i v) (hv : v ≠ 0)
    (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hp : Bound (inward a b) P (-((a:ℤ)*m)))
    (hq : x K^n ∣ zoom a b Q) (hn : a*m+n ≤ b*N) :
    n ≤ b*i+a*(m-1) := by
  obtain ⟨B,R,hw,he,hr⟩ := h
  by_contra! hi
  have ht := hw.zoom hm he ha hb hp hn
  apply hv
  rw [← hr,← entry_zoom a hb R]
  exact ht.cancel hi ((pow_dvd_pow _ hi).trans hq)

theorem AtIndex.read_zero (h : AtIndex P Q m N 0 v) (hn : 0 < N)
    (hm : 0 < m) (hd : (border P).natDegree = m) :
    ∃ R : Polynomial K, R.degree < m ∧ R.coeff (m-1) = v*(border P).coeff m ∧
      border P ∣ border Q-R := by
  have hp : border P ≠ 0 := fun hz => by rw [hz,natDegree_zero] at hd; omega
  obtain ⟨B,R,hw,hr⟩ := h
  obtain ⟨A,u,hu,_,hA,he,hdiv⟩ := hw.lead_coeff hn hd hp
    (by rw [mul_zero,sub_zero,pow_zero,one_mul] : Q-P*0 = x K^0*Q)
  exact ⟨A,hA,by rw [he,hr,hu],hdiv⟩

end J2.Residue
