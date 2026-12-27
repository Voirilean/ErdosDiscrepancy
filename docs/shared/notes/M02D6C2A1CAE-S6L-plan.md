# Ford Lemma 3.2, step 5 (`S_6 → L_s`): remaining work after session `6a0fceb8`

Card `FIX_M02D6C2A1CAE_S6L` (pinned statement `VKS6ToLStatement` of
`docs/shared/notes/M02D6C2A1CAE/S6ToL.lean`) is **true** (its statement is
Ford's display (3.7), p. 18, with the q-corrected transform `VKPhiFromΨ`) but it
is a five-layer formalisation that does not fit in one session.  The layer
"(3.5) ⟹ (3.6)" is **finished and compiles**, see
`docs/shared/notes/M02D6C2A1CAE/S6ToL-transform-draft.lean`.  The remaining
layers are published as maintenance cards `FIX_M02D6C2A1CAE_S6L_TR` and
`FIX_M02D6C2A1CAE_S6L_BD`; after they land, `S6ToL.lean` itself is a short
assembly.  Full route follows.

## 0. Setting

`Φ := VKPhiFromΨ k q Ψ (c : ℤ)`, `N := ⌊P⌋₊`, `M := ⌊Q / (p:ℝ)⌋₊`,
`z i := ((z i).val + 1 : ℕ) : ℤ`, `u i := ((u i).val + 1 : ℕ) : ℤ`.
By `vk_lemma32_defs.2.2` (`Defs.lean`) `Φ` has type `(d,T)`, and by
`vk_jacFirst_phi` `VKJacFirst k d Φ = VKJacFirst k d Ψ`, so the coprimality
condition of `VKS4Cond` is unchanged when passing from `Ψ` to `Φ`.

## 1. Layer A — the transform `(3.5) ⟹ (3.6)` (card `_TR`, draft is done)

`vk_transform` in the draft is exactly Ford's triangular change of variables;
what is left is to unfold `VKPhiFromΨ` and to reindex `Fin (j.val+1) ↔ Icc 1 (j.val+1)`
(see the statement `VKS6ToLTransformStatement` at the end of the draft).

## 2. Layer B — the congruence bound `|B*(m)| ≤ (k-d)! p^{rd + (r-d-1)(r-d)/2}` (card `_BD`)

With `n := k - d`, `s_j := min (d + j + 1, r)`, `φ j := Φ ⟨d + j, _⟩`:

1. `vk_zmod_fiber_card` : for `1 ≤ p`, `s ≤ r`, `b : ℕ`,
   `Fintype.card {v : ZMod (p^r) // (v.val : ℤ) ≡ (b : ℤ) [ZMOD p^s]} ≤ p ^ (r - s)`.
   Proof: inject `v ↦ ((v.val / p ^ s : ℕ) : ZMod (p ^ (r-s)))`; injectivity from
   `Nat.div_add_mod`, `ZMod.natCast_eq_natCast_iff`, `Nat.mod_eq_of_lt`,
   `ZMod.val_injective`.
2. `vk_target_card` : `Fintype.card {v : Fin n → ZMod (p^r) // ∀ j, (v j).val ≡ b j [ZMOD p^(s j)]}
   ≤ ∏ j, p ^ (r - s j)` — pack the Pi-subtype into `∀ j, {x // …}` (hand-made equiv),
   `Fintype.card_pi`, `Finset.prod_le_prod`, and `∏ j : Fin n, p^(r - s j) = p^{(r-d-1)(r-d)/2}`
   (exponent `∑_{j<n} max (0, (r-d-1) - j) = (r-d-1)(r-d)/2`, needs `r ≤ k`).
3. Split `ζ ∈ (ZMod (p^r))^k` as `(ζ₁..ζ_{k-d}, ζ_{k-d+1}..ζ_k)`; the last `d`
   coordinates are free (`p ^ (r*d)` = `Fintype.card (Fin d → ZMod (p^r))`),
   the first `k-d` satisfy, for every choice of the lifts of the targets mod `p^r`,
   a *nonsingular diagonal system mod p^r*, hence `VKWooleyDiagonalStatement`
   (`WooleyLemma.lean`) bounds their number by `∏ j : Fin (k-d), (φ j).natDegree = (k-d)!`
   (the degrees come from `VKPolyType` for `Φ`).
   Combine with `vk_card_fibers` of the draft: `|B*(m)| ≤ p^{rd} * (∏ p^{r-s_j}) * (k-d)!`.

## 3. Layer C — the Cauchy–Schwarz assembly (`FIX_M02D6C2A1CAE_S6L`)

Let `X := {x : (Fin k → Fin N) × (Fin s → Fin M) // ¬ (p:ℤ) ∣ VKJacFirst k d Φ (z x.1)}`,
`μ x j := (∑ i, (Φ j).eval (z x.1 i)) + ((p*q : ℕ) : ℤ)^(j.val+1) * (∑ i, (u x.2 i)^(j.val+1))`,
`ze x i := ((z x.1 i) : ZMod (p^r))`.

1. Inject `VKS6Count` into `{p : X × X // μ p.1 = μ p.2}` using layer A
   (`¬ p ∣ A * B → ¬ p ∣ A`, no primality needed).
2. `vk_key_counting` (abstract): for `mu : X → Y`, `ze : X → ι`, `C : ℕ` with
   `∀ t, card {v : ι // ∃ x, mu x = t ∧ ze x = v} ≤ C`,
   `card {p : X × X // mu p.1 = mu p.2} ≤ C * card {p : X × X // (mu,ze) p.1 = (mu,ze) p.2}`.
   Proof: `vk_card_diag` twice, then per fibre `vk_card_sq_le` with `g := ze`
   (the fibre of `mu` is a Fintype, the image of `ze` on it has card `≤ C` by layer B
   because all its elements solve the *same* congruences — the target only depends
   on `t` since `p^{j+1} ∣ (pq)^{j+1}`).
3. Inject `{p : X × X // (mu,ze) p.1 = (mu,ze) p.2}` into the solution type of
   `VKCountL k s P (Q/p) Φ p q r` (`ze` gives `z_i ≡ w_i [MOD p^r]`, `mu` gives the
   equations of `VKCountLCond`).
4. Multiply out: `(k-d)! * p^{(r-d-1)(r-d)/2 + rd}`.

## 4. Traps found the hard way

* `Finset.sum_eq_single` in this Mathlib has arguments
  `(a) (h₀ : ∀ b ∈ s, b ≠ a → f b = 0) (h : ¬(a ∉ s))`, in that order.
* `Fintype.card_subtype` does not rewrite with `rw`; use `Fintype.card_congr`
  with `Equiv.sigmaFiberEquiv` instead (see `vk_card_fibers`, `vk_card_diag`).
* `Finset.sum_mul_sum` needs `pow_two` first; `Finset.sum_div` is stated as
  `(∑ f)/a = ∑ (f/a)`; `nsmul_eq_mul` inserts a `Nat.cast` in `ℝ`.
* Reindexing `Icc 1 n ↔ range n` needs `f (l+1)` (not `f (1+l)`): `vk_sum_Icc_one_eq_range`.
