module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Homology.Embedding.TruncLEHomology
public import Mathlib.Algebra.Homology.Single
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Good lower truncation of the chain complexes in Wall's argument

The relative chain complexes used for HTT Remark 5.4.1.6 are indexed by natural
degrees with downward differentials. In Mathlib's embedding convention, their
good lower truncation is `truncLE` for translation of the downward shape.
-/

public section

open CategoryTheory Limits HomologicalComplex

namespace HigherToposTheory

universe u v

variable {R : Type u} [Ring R] (C : ChainComplex (ModuleCat.{v} R) ℕ)

/-- The embedding of natural chain degrees sending `j` to `j + n`. -/
abbrev wallTailEmbedding (n : ℕ) :
    (ComplexShape.down ℕ).Embedding (ComplexShape.down ℕ) :=
  ComplexShape.embeddingDown'Add 1 n

instance wallTailEmbedding_isTruncLE (n : ℕ) : (wallTailEmbedding n).IsTruncLE :=
  inferInstanceAs ((ComplexShape.embeddingDown'Add (1 : ℕ) n).IsTruncLE)

private theorem tailEmbedding_eq {n i : ℕ} (h : n ≤ i) :
    (wallTailEmbedding n).f (i - n) = i := by
  change i - n + n = i
  omega

private theorem tailEmbedding_le (n j : ℕ) : n ≤ (wallTailEmbedding n).f j := by
  change n ≤ j + n
  omega

private theorem tailBoundary {n : ℕ} (h : 0 < n) :
    (wallTailEmbedding n).BoundaryLE 0 := by
  apply (wallTailEmbedding n).boundaryLE (k' := n - 1)
  · change n - 1 + 1 = 0 + n
    omega
  · intro j hj
    have := tailEmbedding_le n j
    omega

private theorem not_tailBoundary {n j : ℕ} (h : 0 < j) :
    ¬ (wallTailEmbedding n).BoundaryLE j :=
  (wallTailEmbedding n).not_boundaryLE_prev (j := j - 1)
    (show j - 1 + 1 = j by omega)

/-- The good lower truncation, retaining chain degrees at and above `n`. -/
noncomputable abbrev wallLowerTruncation (n : ℕ) : ChainComplex (ModuleCat.{v} R) ℕ :=
  C.truncLE (wallTailEmbedding n)

/-- The actual inclusion of the good lower truncation into the original complex. -/
noncomputable abbrev wallLowerTruncationι (n : ℕ) : wallLowerTruncation C n ⟶ C :=
  C.ιTruncLE (wallTailEmbedding n)

/-- The good lower truncation is zero in each degree below the cutoff. -/
theorem isZero_wallLowerTruncation_X {n i : ℕ} (hi : i < n) :
    IsZero ((wallLowerTruncation C n).X i) :=
  (wallLowerTruncation C n).isZero_X_of_isStrictlySupported (wallTailEmbedding n) i
    (fun j hj ↦ hi.not_ge (hj ▸ tailEmbedding_le n j))

private theorem truncationInclusion_f_off_boundary {n j i : ℕ} (hi : (wallTailEmbedding n).f j = i)
    (hj : ¬ (wallTailEmbedding n).BoundaryLE j) :
    (wallLowerTruncationι C n).f i = (C.truncLEXIso (wallTailEmbedding n) hi hj).hom := by
  have hj' : ¬ (wallTailEmbedding n).op.BoundaryGE j := by simpa using hj
  apply Quiver.Hom.op_inj
  change (C.op.πTruncGE (wallTailEmbedding n).op).f i =
    (C.op.truncGEXIso (wallTailEmbedding n).op hi hj').inv
  rw [πTruncGE, (wallTailEmbedding n).op.liftExtend_f _ _ hi,
    C.op.restrictionToTruncGE'_f_eq_iso_hom_iso_inv (wallTailEmbedding n).op hi hj']
  simp [truncGEXIso, Category.assoc]
  rfl

/-- Above the cutoff the inclusion is a degreewise isomorphism to the original module. -/
noncomputable def wallLowerTruncationXIsoAbove {n i : ℕ} (hi : n < i) :
    (wallLowerTruncation C n).X i ≅ C.X i :=
  C.truncLEXIso (wallTailEmbedding n) (tailEmbedding_eq hi.le)
    (not_tailBoundary (by omega))

/-- Above the cutoff the term isomorphism is the component of the inclusion. -/
theorem wallLowerTruncationι_f_above {n i : ℕ} (hi : n < i) :
    (wallLowerTruncationι C n).f i = (wallLowerTruncationXIsoAbove C hi).hom :=
  truncationInclusion_f_off_boundary C _ _

private theorem not_tailBoundary_zero : ¬ (wallTailEmbedding 0).BoundaryLE 0 := by
  intro h
  have := h.1
  rw [show (wallTailEmbedding 0).f 0 = 0 from rfl] at this
  change (ComplexShape.down ℕ).next 0 + 1 = 0 at this
  omega

private noncomputable def cyclesZeroIso : C.cycles 0 ≅ C.X 0 :=
  C.iCyclesIso 0 0
    ((ComplexShape.down ℕ).next_eq_self 0 (by
      intro h
      change _ + 1 = 0 at h
      omega))
    (C.shape _ _ (by decide))

/-- The term in the cutoff degree is the original module of cycles, also at cutoff zero. -/
noncomputable def wallLowerTruncationXIsoCycles (n : ℕ) :
    (wallLowerTruncation C n).X n ≅ C.cycles n :=
  match n with
  | 0 => C.truncLEXIso (wallTailEmbedding 0) (i := 0) rfl not_tailBoundary_zero ≪≫
      (cyclesZeroIso C).symm
  | n + 1 => C.truncLEXIsoCycles (wallTailEmbedding (n + 1)) (by change 0 + (n + 1) = n + 1; omega)
      (tailBoundary (Nat.zero_lt_succ n))

/-- In the cutoff degree the inclusion is the inclusion of the original cycles. -/
@[reassoc]
theorem wallLowerTruncationι_f_cutoff (n : ℕ) :
    (wallLowerTruncationι C n).f n =
      (wallLowerTruncationXIsoCycles C n).hom ≫ C.iCycles n := by
  cases n with
  | zero =>
      rw [truncationInclusion_f_off_boundary C (i := 0) rfl not_tailBoundary_zero]
      simp [wallLowerTruncationXIsoCycles, ← (show (cyclesZeroIso C).hom = C.iCycles 0 from rfl)]
  | succ n =>
      have hb := tailBoundary (Nat.zero_lt_succ n)
      let e := (wallTailEmbedding (n + 1)).op
      have he : e.f 0 = n + 1 := by
        change 0 + (n + 1) = n + 1
        omega
      have hb' : e.BoundaryGE 0 := by simpa [e] using hb
      apply Quiver.Hom.op_inj
      change (C.op.πTruncGE e).f (n + 1) = (C.iCycles (n + 1)).op ≫
        (C.opcyclesOpIso (n + 1)).inv ≫ (C.op.truncGEXIsoOpcycles e he hb').inv
      have hcycles : C.op.pOpcycles (n + 1) ≫ (C.opcyclesOpIso (n + 1)).hom =
          (C.iCycles (n + 1)).op :=
        (C.sc (n + 1)).op_pOpcycles_opcyclesOpIso_hom
      rw [πTruncGE, e.liftExtend_f _ _ he,
        C.op.restrictionToTruncGE'_f_eq_iso_hom_pOpcycles_iso_inv e he hb', ← hcycles]
      simp [truncGEXIsoOpcycles, Category.assoc]
      rfl

/-- The actual inclusion induces an isomorphism on homology at and above the cutoff. -/
noncomputable def wallLowerTruncationHomologyIso {n i : ℕ} (hi : n ≤ i) :
    (wallLowerTruncation C n).homology i ≅ C.homology i :=
  have : QuasiIsoAt (wallLowerTruncationι C n) i :=
    C.quasiIsoAt_ιTruncLE (wallTailEmbedding n) (tailEmbedding_eq hi)
  asIso (homologyMap (wallLowerTruncationι C n) i)

@[simp]
theorem wallLowerTruncationHomologyIso_hom {n i : ℕ} (hi : n ≤ i) :
    (wallLowerTruncationHomologyIso C hi).hom = homologyMap (wallLowerTruncationι C n) i := by
  simp [wallLowerTruncationHomologyIso]

/-- The actual inclusion is a quasi-isomorphism precisely when the discarded homology vanishes. -/
theorem quasiIso_wallLowerTruncationι_iff (n : ℕ) :
    QuasiIso (wallLowerTruncationι C n) ↔ ∀ i < n, C.ExactAt i := by
  rw [C.quasiIso_ιTruncLE_iff_isSupported (wallTailEmbedding n)]
  constructor
  · intro h i hi
    exact h.exactAt i (fun j hj ↦ hi.not_ge (hj ▸ tailEmbedding_le n j))
  · intro h
    exact ⟨fun i hi ↦ h i (lt_of_not_ge (fun hni ↦ hi (i - n) (tailEmbedding_eq hni)))⟩

/-- Finiteness of the cutoff cycles and of the terms above the cutoff gives finite truncation
terms. -/
theorem finite_wallLowerTruncation_X (n i : ℕ) [Module.Finite R (C.cycles n)]
    (hC : ∀ j > n, Module.Finite R (C.X j)) : Module.Finite R ((wallLowerTruncation C n).X i) := by
  rcases lt_trichotomy i n with hi | rfl | hi
  · have := ModuleCat.subsingleton_of_isZero (isZero_wallLowerTruncation_X C hi)
    infer_instance
  · exact Module.Finite.equiv (wallLowerTruncationXIsoCycles C i).symm.toLinearEquiv
  · have := hC i hi
    exact Module.Finite.equiv (wallLowerTruncationXIsoAbove C hi).symm.toLinearEquiv

/-- Projectivity of the cutoff cycles and of the terms above the cutoff gives projective
truncation terms. -/
theorem projective_wallLowerTruncation_X (n i : ℕ) [Module.Projective R (C.cycles n)]
    (hC : ∀ j > n, Module.Projective R (C.X j)) :
    Module.Projective R ((wallLowerTruncation C n).X i) := by
  rcases lt_trichotomy i n with hi | rfl | hi
  · have := ModuleCat.subsingleton_of_isZero (isZero_wallLowerTruncation_X C hi)
    infer_instance
  · exact Module.Projective.of_equiv (wallLowerTruncationXIsoCycles C i).symm.toLinearEquiv
  · have := hC i hi
    exact Module.Projective.of_equiv (wallLowerTruncationXIsoAbove C hi).symm.toLinearEquiv

/-- When the original terms and cutoff cycles are projective and the complex is exact below the
cutoff, the actual inclusion has a chain homotopy inverse. -/
theorem homotopyEquivalences_wallLowerTruncationι (n : ℕ)
    [∀ i, Module.Projective R (C.X i)] [Module.Projective R (C.cycles n)]
    (hExact : ∀ i < n, C.ExactAt i) :
    homotopyEquivalences _ _ (wallLowerTruncationι C n) := by
  have : ∀ i, Projective (C.X i) := fun _ ↦ inferInstance
  have : ∀ i, Projective ((wallLowerTruncation C n).X i) := fun i ↦ by
    have := projective_wallLowerTruncation_X C n i (fun _ _ ↦ inferInstance)
    infer_instance
  exact (ChainComplex.quasiIso_iff_of_projective _).mp
    ((quasiIso_wallLowerTruncationι_iff C n).mpr hExact)

/-- An upper support bound at or above the cutoff is preserved by good lower truncation. -/
theorem isZero_wallLowerTruncation_X_above {n N : ℕ} (hn : n ≤ N)
    (hC : ∀ i > N, IsZero (C.X i)) {i : ℕ} (hi : N < i) :
    IsZero ((wallLowerTruncation C n).X i) :=
  (hC i hi).of_iso (wallLowerTruncationXIsoAbove C (hn.trans_lt hi))

/-- When the incoming differential is zero, the cutoff term identifies with the original
homology by the cycle quotient map. -/
noncomputable def wallLowerTruncationTopIsoHomology (n : ℕ) (h : C.d (n + 1) n = 0) :
    (wallLowerTruncation C n).X n ≅ C.homology n :=
  wallLowerTruncationXIsoCycles C n ≪≫
    C.isoHomologyπ (n + 1) n ((ComplexShape.down ℕ).prev_eq' (by rfl)) h

@[reassoc (attr := simp)]
theorem wallLowerTruncationTopIsoHomology_hom (n : ℕ) (h : C.d (n + 1) n = 0) :
    (wallLowerTruncationTopIsoHomology C n h).hom =
      (wallLowerTruncationXIsoCycles C n).hom ≫ C.homologyπ n := by
  simp [wallLowerTruncationTopIsoHomology]

/-- When the original terms above the cutoff vanish, good lower truncation is the single
complex on the original homology module at the cutoff. -/
noncomputable def wallLowerTruncationIsoSingle (n : ℕ) (hC : ∀ i > n, IsZero (C.X i)) :
    wallLowerTruncation C n ≅
      (single (ModuleCat.{v} R) (ComplexShape.down ℕ) n).obj (C.homology n) := by
  have hzero (i : ℕ) (hi : i ≠ n) : IsZero ((wallLowerTruncation C n).X i) :=
    (lt_or_gt_of_ne hi).elim (isZero_wallLowerTruncation_X C)
      (isZero_wallLowerTruncation_X_above C le_rfl hC)
  have hin : C.d (n + 1) n = 0 := (hC _ (Nat.lt_succ_self n)).eq_of_src _ _
  refine Hom.isoOfComponents (fun i ↦ if hi : i = n then ?_ else
    (hzero i hi).iso (isZero_single_obj_X _ _ _ _ hi)) ?_
  · subst i
    exact wallLowerTruncationTopIsoHomology C n hin ≪≫ (singleObjXSelf _ _ _).symm
  · intro i j hij
    have hne : i ≠ j := by
      change j + 1 = i at hij
      omega
    have hd : (wallLowerTruncation C n).d i j = 0 := by
      by_cases hi : i = n
      · exact (hzero j (hi ▸ hne.symm)).eq_of_tgt _ _
      · exact (hzero i hi).eq_of_src _ _
    simp [hd]

end HigherToposTheory
