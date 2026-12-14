module
public import PrimeShifts.PrimePairCutoff
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Totient
@[expose] public section

/-!
# Translating two affine forms into the existing pair sieve

The working modulus m is a multiple of the progression stride w and
of 2. At every sieve prime outside m we undo the stride. At primes
dividing m the new displacement is zero and the origin is arbitrary.
The Selberg denominator only sees the prime support of m times the
original displacement.
-/

namespace PrimeShifts
open Finset

def partnerSievePrimes (m z : ℕ) : ℕ :=
  ∏ r ∈ (Nat.primesLE z).filter (fun p => ¬p ∣ m), r

theorem partnerSievePrimes_coprime (m z : ℕ) : m.Coprime (partnerSievePrimes m z) := by
  have h (s : Finset ℕ) (hs : ∀ r ∈ s, m.Coprime r) : m.Coprime (∏ r ∈ s, r) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [prod_insert ha]
      exact (hs a (mem_insert_self _ _)).mul_right (ih fun r hr => hs r (mem_insert_of_mem hr))
  apply h
  intro r hr
  obtain ⟨hr,hd⟩ := mem_filter.mp hr
  exact ((Nat.mem_primesLE.mp hr).2.coprime_iff_not_dvd.mpr hd).symm

theorem partnerSievePrimes_dvd {r m z : ℕ} (hr : r.Prime) (hz : r ∣ primorial z)
    (hm : ¬r ∣ m) : r ∣ partnerSievePrimes m z := by
  exact dvd_prod_of_mem (fun x => x) (mem_filter.mpr
    ⟨Nat.mem_primesLE.mpr ⟨hr.dvd_primorial_iff.mp hz,hr⟩,hm⟩)

/-- Choose a translated origin with any prescribed residue modulo m.
This works also for the displacement, by prescribing residue zero. -/
theorem partner_crt_translate (m w z a t : ℕ) (hw : w ∣ m) :
    ∃ u : ℕ, u ≡ t [MOD m] ∧ w*u ≡ a [MOD partnerSievePrimes m z] := by
  have hc := partnerSievePrimes_coprime m z
  obtain ⟨x,hx,ha⟩ := Nat.chineseRemainder (hc.of_dvd_left hw) 0 a
  obtain ⟨y, rfl⟩ := Nat.modEq_zero_iff_dvd.mp hx
  obtain ⟨u,ht,hy⟩ := Nat.chineseRemainder hc t y
  exact ⟨u,ht,(hy.mul_left w).trans ha⟩

/-- The surrogate displacement k can be large. Its size is irrelevant
because only primes up to z enter the denominator. -/
theorem partner_crt_support {m w z d k : ℕ} (hw : w ∣ m) (hm : m ∣ k)
    (hk : w*k ≡ d [MOD partnerSievePrimes m z]) {r : ℕ}
    (hr : r.Prime) (hz : r ∣ primorial z) : r ∣ k ↔ r ∣ m*d := by
  by_cases h : r ∣ m
  · exact iff_of_true (dvd_trans h hm) (dvd_mul_of_dvd_left h _)
  have hn : ¬r ∣ w := fun h' => h (dvd_trans h' hw)
  have he := hk.dvd_iff (partnerSievePrimes_dvd hr hz h)
  rw [hr.dvd_mul,or_iff_right hn] at he
  rwa [hr.dvd_mul,or_iff_right h]

theorem partner_crt_survival {m w z a t u i : ℕ}
    (ht : u ≡ t [MOD m]) (ha : w*u ≡ a [MOD partnerSievePrimes m z])
    (hgood : (primorial z).Coprime (a+w*i)) (hclass : m.Coprime (t+i)) :
    (primorial z).Coprime (u+i) := by
  apply Nat.coprime_of_dvd
  intro r hr hz h
  by_cases hm : r ∣ m
  · have ht' := ((ht.add_right i).dvd_iff hm).mp h
    exact (hr.coprime_iff_not_dvd.mp (hclass.of_dvd_left hm)) ht'
  · have hs := ((ha.add_right (w*i)).dvd_iff (partnerSievePrimes_dvd hr hz hm)).mp
      (by rw [← mul_add]; exact dvd_mul_of_dvd_right h _)
    exact (hr.coprime_iff_not_dvd.mp (hgood.of_dvd_left hz)) hs

theorem partner_crt_pair {m w z a d k t u i : ℕ}
    (ht : u ≡ t [MOD m]) (ha : w*u ≡ a [MOD partnerSievePrimes m z])
    (hm : m ∣ k) (hk : w*k ≡ d [MOD partnerSievePrimes m z])
    (hp : (a+w*i).Prime) (hq : (a+d+w*i).Prime) (hz : z < a+w*i)
    (hclass : m.Coprime (t+i)) :
    (primorial z).Coprime ((u+i)*(u+i+k)) := by
  have ht' : u+k ≡ t [MOD m] := by
    simpa using ht.add (Nat.modEq_zero_iff_dvd.mpr hm)
  have ha' : w*(u+k) ≡ a+d [MOD partnerSievePrimes m z] := by
    rw [mul_add]; exact ha.add hk
  have h1 := partner_crt_survival ht ha (prime_coprime_primorial _ _ hp hz) hclass
  have h2 := partner_crt_survival ht' ha' (prime_coprime_primorial _ _ hq (by omega)) hclass
  rw [show u+i+k = u+k+i by omega]
  exact h1.mul_right h2

end PrimeShifts
