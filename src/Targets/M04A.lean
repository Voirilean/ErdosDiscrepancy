import ErdosDiscrepancy.Impl.BorweinChoiCoons.Basic
import ErdosDiscrepancy.Specs.Statements

open scoped BigOperators Classical
open ErdosDiscrepancy.Specs.Statements
open ErdosDiscrepancy.Impl.BorweinChoiCoons

theorem verify_m04a_ofPrimes_one (v : ℕ → ℂ) : ofPrimes v 1 = 1 :=
  ofPrimes_one v

theorem verify_m04a_ofPrimes_mul (v : ℕ → ℂ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    : ofPrimes v (m * n) = ofPrimes v m * ofPrimes v n :=
  ofPrimes_mul v hm hn

theorem verify_m04a_ofPrimes_prime {v : ℕ → ℂ} {p : ℕ} (hp : p.Prime) :
    ofPrimes v p = v p := ofPrimes_prime hp

theorem verify_m04a_ofPrimes_isCM (v : ℕ → ℂ) :
    IsCompletelyMultiplicative (ofPrimes v) := ofPrimes_isCompletelyMultiplicative v

theorem verify_m04a_ofPrimes_norm_one {v : ℕ → ℂ} (hv : ∀ p : ℕ, p.Prime → ‖v p‖ = 1)
    {n : ℕ} (hn : 1 ≤ n) : ‖ofPrimes v n‖ = 1 :=
  ofPrimes_norm_one hv hn

theorem verify_m04a_tildeChi_isCM (g : ℕ → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    : IsCompletelyMultiplicative (tildeChi g χ t) :=
  tildeChi_isCompletelyMultiplicative g χ t

theorem verify_m04a_hFac_isCM (g : ℕ → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    : IsCompletelyMultiplicative (hFac g χ t) :=
  hFac_isCompletelyMultiplicative g χ t

theorem verify_m04a_tildeChi_norm_one {g : ℕ → ℂ} (hg : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ‖tildeChi g χ t n‖ = 1 := tildeChi_norm_one hg χ t hn

theorem verify_m04a_hFac_norm_one {g : ℕ → ℂ} (hg : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ‖hFac g χ t n‖ = 1 := hFac_norm_one hg χ t hn

theorem verify_m04a_tildeChi_prime_of_not_dvd {g : ℕ → ℂ} {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ) {p : ℕ} (hp : ¬ p ∣ q) (hpprime : p.Prime) :
    tildeChi g χ t p = χ (p : ZMod q) := tildeChi_prime_of_not_dvd χ t hp hpprime

theorem verify_m04a_tildeChi_prime_of_dvd {g : ℕ → ℂ} {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ) {p : ℕ} (hp : p ∣ q) (hpprime : p.Prime)
    : tildeChi g χ t p = g p * (p : ℂ) ^ (-(t : ℂ) * Complex.I) :=
  tildeChi_prime_of_dvd χ t hp hpprime

theorem verify_m04a_hFac_prime_of_dvd {g : ℕ → ℂ} {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ) {p : ℕ} (hp : p ∣ q) :
    hFac g χ t p = 1 := hFac_prime_of_dvd χ t hp

theorem verify_m04a_hFac_prime_of_not_dvd {g : ℕ → ℂ} {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ) {p : ℕ} (hp : ¬ p ∣ q) (hpprime : p.Prime) :
    hFac g χ t p = g p * starRingEnd ℂ (χ (p : ZMod q)) * (p : ℂ) ^ (-(t : ℂ) * Complex.I) :=
  hFac_prime_of_not_dvd χ t hp hpprime

theorem verify_m04a_factorization_eq {g : ℕ → ℂ} (hg : IsCompletelyMultiplicative g)
    (hgunit : ∀ n : ℕ, 1 ≤ n → ‖g n‖ = 1) {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    g n = tildeChi g χ t n * (n : ℂ) ^ ((t : ℂ) * Complex.I) * hFac g χ t n :=
  factorization_eq hg hgunit χ t hn

theorem verify_m04a_pretentiousDist_eq_pret1 (g : ℕ → ℂ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t X : ℝ) :
    pretentiousDist g χ t X =
      pret1 (fun p => g p * starRingEnd ℂ (χ (p : ZMod q)) * (p : ℂ) ^ (-(t : ℂ) * Complex.I)) X :=
  pretentiousDist_eq_pret1 g χ t X

theorem verify_m04a_pret1_mono {f : ℕ → ℂ} {Y Z : ℝ} (hYZ : Y ≤ Z)
    (hf : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Z → (f p).re ≤ 1) :
    pret1 f Y ≤ pret1 f Z := pret1_mono hYZ hf

theorem verify_m04a_pretentious_triangle {f₁ f₂ : ℕ → ℂ} {Y : ℝ}
    (h₁ : ∀ p ∈ primesTo Y, ‖f₁ p‖ ≤ 1) (h₂ : ∀ p ∈ primesTo Y, ‖f₂ p‖ ≤ 1) :
    pret1 (fun p => f₁ p * starRingEnd ℂ (f₂ p)) Y ≤ 2 * pret1 f₁ Y + 2 * pret1 f₂ Y :=
  pretentious_triangle h₁ h₂

theorem verify_m04a_hFac_pret1_le {g : ℕ → ℂ} {q : ℕ} (χ : DirichletCharacter ℂ q) (t X : ℝ)
    : pret1 (hFac g χ t) X ≤ pretentiousDist g χ t X :=
  hFac_pret1_le χ t X