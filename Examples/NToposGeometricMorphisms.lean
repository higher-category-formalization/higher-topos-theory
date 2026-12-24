module

import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import HigherToposTheory.Chapter5.Presheaves
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter5.TruncatedObjects
import HigherToposTheory.Chapter6.NToposGeometricMorphisms
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import HigherToposTheory.Chapter6.TruncatedObjectLocalizations
import HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import HigherToposTheory.Chapter6.ZeroToposClassification
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.SheafLimits

/-!
# Examples for HTT Definition 6.4.5.1

Concrete positive and negative witnesses for geometric morphisms of `n`-topoi, `Fun_*(X, Y)`, and
`Top^R_n ⊆ Cat_∞` across ranks `n = 0`, `n = 1`, and `n = ∞`:

1. **`n = 0` (locales / frames `Bool` and `Bool × Bool`)**:
   - Both `N(ULift Bool)` and `N(ULift (Bool × Bool))` are `0`-topoi (`topR 0` vertices).
   - Positive: `(x, y) ↦ x ⊓ y` has left exact left adjoint `b ↦ (b, b)` (which itself admits left
     adjoint `(x, y) ↦ x ⊔ y`), yielding a non-identity geometric morphism in `Fun_*` and `Top^R_0`.
   - Negative: the first projection `(x, y) ↦ x` admits a left adjoint `b ↦ (b, false)`, yet fails
     to be a geometric morphism (not in `Fun_*`, not an edge of `Top^R_0`) because `b ↦ (b, false)`
     does not preserve the terminal element `⊤`.
2. **`n = 1` (discrete spaces `τ≤0 𝒮`)**:
   - `Sets = τ≤0 𝒮` is a `1`-topos (vertex of `Top^R_1`) and not a `0`-topos (not in `Top^R_0`).
   - Its identity is a geometric morphism in `Fun_*` and `Top^R_1`.
3. **`n = ∞` (`𝒮` and its slice `𝒮_{/twoPoints}`)**:
   - Both `𝒮` and `𝒮_{/twoPoints}` are `∞`-topoi (vertices of `Top^R_∞`), while `𝒮` is not a
     `0`-topos.
   - Positive: the slice pushforward `π_* : 𝒮_{/twoPoints} ⟶ 𝒮` (HTT Proposition 6.3.5.1) is a
     geometric morphism in `Fun_*` and `Top^R_∞`.
   - Negative: the slice pullback `π^* : 𝒮 ⟶ 𝒮_{/twoPoints}` admits the left adjoint
     `π_! : 𝒮_{/twoPoints} ⟶ 𝒮`, yet is NOT a geometric morphism (not in `Fun_*`, not an edge of
     `Top^R_∞`), because `π_!` sends the final object `id_twoPoints` to `twoPoints`, which is not
     final in `𝒮`.
-/

open CategoryTheory Limits HigherToposTheory HigherToposTheory.NToposGeometricMorphisms
  Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

namespace HigherToposTheoryExamples.NToposGeometricMorphisms

noncomputable section

/-! ### Part 1: Rank `n = 0` (frames `Bool` and `Bool × Bool`) -/

/-- The lifted 2-element locale nerve `N(ULift Bool)`. -/
abbrev BoolLocaleNerve : SSet.{1} := nerve (ULift.{1} Bool)

/-- The lifted 4-element locale nerve `N(ULift (Bool × Bool))`. -/
abbrev BoolPairLocaleNerve : SSet.{1} := nerve (ULift.{1} (Bool × Bool))

private def posetNerveToULiftIso (P : Type 0) [PartialOrder P] :
    nerve (ULift.{1} P) ≅ (SSet.uliftFunctor.{1, 0}).obj (nerve P) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun F ↦ ULift.up (F ⋙ (show Monotone (ULift.down : ULift.{1} P → P) from
        fun _ _ h ↦ h).functor)
      invFun := fun F ↦ F.down ⋙ (show Monotone (ULift.up : P → ULift.{1} P) from
        fun _ _ h ↦ h).functor
      left_inv := fun _ ↦ CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
      right_inv := fun _ ↦ ULift.ext
        (CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)) })
    (fun _ ↦ rfl)

private theorem isTopos_zero_of_frame (P : Type 0) [Order.Frame P] :
    IsTopos.{0, 1} 0 (nerve (ULift.{1} P)) := by
  change IsNTopos.{0, 1} 0 (nerve (ULift.{1} P))
  rw [isNTopos_zero_iff_isLiteralZeroTopos, isLiteralZeroTopos_iff_exists_locale]
  exact ⟨P, inferInstance, Order.Frame.isLocale P,
    (posetNerveToULiftIso P).hom, categoricalEquivalences.of_isIso _⟩

theorem isTopos_zero_boolLocale : IsTopos.{0, 1} 0 BoolLocaleNerve :=
  isTopos_zero_of_frame Bool

theorem isTopos_zero_boolPairLocale : IsTopos.{0, 1} 0 BoolPairLocaleNerve :=
  isTopos_zero_of_frame (Bool × Bool)

/-- Vertex of `largeCatInfinity.{0}` corresponding to `BoolLocaleNerve`. -/
def boolLocaleVertex : largeCatInfinity.{0} _⦋0⦌ :=
  catInfinity.vertexEquiv.symm ⟨BoolLocaleNerve, inferInstance⟩

/-- Vertex of `largeCatInfinity.{0}` corresponding to `BoolPairLocaleNerve`. -/
def boolPairLocaleVertex : largeCatInfinity.{0} _⦋0⦌ :=
  catInfinity.vertexEquiv.symm ⟨BoolPairLocaleNerve, inferInstance⟩

theorem boolLocaleVertex_mem_topR_zero :
    boolLocaleVertex ∈ (topR.{0} 0).obj (op ⦋0⦌) := by
  rw [mem_topR_obj_zero_iff]
  simpa [boolLocaleVertex] using isTopos_zero_boolLocale

theorem boolPairLocaleVertex_mem_topR_zero :
    boolPairLocaleVertex ∈ (topR.{0} 0).obj (op ⦋0⦌) := by
  rw [mem_topR_obj_zero_iff]
  simpa [boolPairLocaleVertex] using isTopos_zero_boolPairLocale

/-- Join map `f_! : ULift (Bool × Bool) →o ULift Bool`, left adjoint to the diagonal. -/
def diagLeft : ULift.{1} (Bool × Bool) →o ULift.{1} Bool where
  toFun p := ULift.up (p.down.1 ⊔ p.down.2)
  monotone' _ _ h := ULift.up_le.2 (sup_le_sup h.1 h.2)

/-- Diagonal frame homomorphism `f^* : ULift Bool →o ULift (Bool × Bool)`. -/
def diagPullback : ULift.{1} Bool →o ULift.{1} (Bool × Bool) where
  toFun b := ULift.up (b.down, b.down)
  monotone' _ _ h := ULift.up_le.2 ⟨h, h⟩

/-- Meet map `f_* : ULift (Bool × Bool) →o ULift Bool`, right adjoint to the diagonal. -/
def diagPushforward : ULift.{1} (Bool × Bool) →o ULift.{1} Bool where
  toFun p := ULift.up (p.down.1 ⊓ p.down.2)
  monotone' _ _ h := ULift.up_le.2 (inf_le_inf h.1 h.2)

private theorem galois_diagLeft_diagPullback : GaloisConnection diagLeft diagPullback := by
  intro a b
  change a.down.1 ⊔ a.down.2 ≤ b.down ↔ a.down.1 ≤ b.down ∧ a.down.2 ≤ b.down
  exact sup_le_iff

private theorem galois_diagPullback_diagPushforward :
    GaloisConnection diagPullback diagPushforward := by
  intro a b
  change (a.down ≤ b.down.1 ∧ a.down ≤ b.down.2) ↔ a.down ≤ b.down.1 ⊓ b.down.2
  exact le_inf_iff.symm

/-- **Positive `n = 0` witness**: `nerveMap diagPushforward` is a geometric morphism of
`0`-topoi from `N(ULift (Bool × Bool))` to `N(ULift Bool)`. -/
def diagGeometricMorphism :
    NToposGeometricMorphism.{0, 1} 0 BoolPairLocaleNerve BoolLocaleNerve where
  sourceTopos := isTopos_zero_boolPairLocale
  targetTopos := isTopos_zero_boolLocale
  pushforward := nerveMap diagPushforward.monotone.functor
  inverseImage := nerveMap diagPullback.monotone.functor
  adjunction := isQuasicategoryLeftAdjoint_nerveMap galois_diagPullback_diagPushforward.adjunction
  leftExact :=
    (isQuasicategoryLeftAdjoint_nerveMap galois_diagLeft_diagPullback.adjunction).isLeftExact_right
      isTopos_zero_boolLocale.admitsFiniteColimits_op

theorem diagPushforward_mem_funGeometric :
    SSet.functionSpaceVertexEquiv BoolPairLocaleNerve BoolLocaleNerve
      (nerveMap diagPushforward.monotone.functor) ∈
        (funGeometric BoolPairLocaleNerve BoolLocaleNerve).obj (op ⦋0⦌) :=
  (functionSpaceVertexEquiv_mem_funGeometric_iff _).2 diagGeometricMorphism.isGeometricMorphism

/-- Edge of `largeCatInfinity.{0}` corresponding to `nerveMap diagPushforward`. -/
def diagCatEdge : largeCatInfinity.{0}.Edge boolPairLocaleVertex boolLocaleVertex :=
  edgeOfFunctor (C := ⟨BoolPairLocaleNerve, inferInstance⟩) (D := ⟨BoolLocaleNerve, inferInstance⟩)
    (nerveMap diagPushforward.monotone.functor)

theorem diagCatEdge_mem_topR_zero :
    diagCatEdge.edge ∈ (topR.{0} 0).obj (op ⦋1⦌) :=
  (edgeOfFunctor_mem_topR_iff 0 (C := ⟨BoolPairLocaleNerve, inferInstance⟩)
    (D := ⟨BoolLocaleNerve, inferInstance⟩) (nerveMap diagPushforward.monotone.functor)).2
    ⟨isTopos_zero_boolPairLocale, isTopos_zero_boolLocale,
      diagGeometricMorphism.isGeometricMorphism⟩

/-- Non-left-exact left adjoint `g^* : ULift Bool →o ULift (Bool × Bool)`, `b ↦ (b, false)`. -/
def fstLeft : ULift.{1} Bool →o ULift.{1} (Bool × Bool) where
  toFun b := ULift.up (b.down, false)
  monotone' _ _ h := ULift.up_le.2 ⟨h, le_rfl⟩

/-- First projection `g_* : ULift (Bool × Bool) →o ULift Bool`, `(x, y) ↦ x`. -/
def fstRight : ULift.{1} (Bool × Bool) →o ULift.{1} Bool where
  toFun p := ULift.up p.down.1
  monotone' _ _ h := ULift.up_le.2 h.1

private theorem galois_fstLeft_fstRight : GaloisConnection fstLeft fstRight := by
  intro a b
  change (a.down ≤ b.down.1 ∧ false ≤ b.down.2) ↔ a.down ≤ b.down.1
  simp

/-- The first projection `nerveMap fstRight` genuinely admits a left adjoint (`nerveMap fstLeft`). -/
theorem fstRight_hasLeftAdjoint :
    IsQuasicategoryLeftAdjoint (nerveMap fstLeft.monotone.functor)
      (nerveMap fstRight.monotone.functor) :=
  isQuasicategoryLeftAdjoint_nerveMap galois_fstLeft_fstRight.adjunction

/-- **Negative `n = 0` witness**: `nerveMap fstLeft` is not left exact because it does not
preserve the terminal object `⊤ = true`. -/
theorem not_isLeftExact_fstLeft : ¬ IsLeftExact (nerveMap fstLeft.monotone.functor) := by
  intro hlex
  have htop : IsFinal BoolLocaleNerve (nerveEquiv.symm (ULift.up true)) :=
    (isFinal_nerve_iff_nonempty_isTerminal _).2 ⟨IsTerminal.ofUniqueHom
      (fun x ↦ homOfLE (show x.down ≤ true by cases x.down <;> decide))
      (fun _ _ ↦ Subsingleton.elim _ _)⟩
  have himg : IsFinal BoolPairLocaleNerve
      ((nerveMap fstLeft.monotone.functor).app (op ⦋0⦌) (nerveEquiv.symm (ULift.up true))) :=
    hlex.isFinal_image htop
  have hval : (nerveMap fstLeft.monotone.functor).app (op ⦋0⦌) (nerveEquiv.symm (ULift.up true)) =
      nerveEquiv.symm (ULift.up (true, false)) := by
    apply nerveEquiv.injective
    rfl
  rw [hval] at himg
  obtain ⟨t⟩ := (isFinal_nerve_iff_nonempty_isTerminal _).1 himg
  have hle : (true, true) ≤ (true, false) :=
    ULift.up_le.1 (leOfHom (t.from (ULift.up (true, true))))
  exact (by decide : ¬ ((true, true) ≤ (true, false))) hle

/-- **Negative `n = 0` witness**: `nerveMap fstRight` admits a left adjoint between `0`-topoi,
yet is NOT a geometric morphism and does NOT belong to `Fun_*`. -/
theorem not_isGeometricMorphism_fstRight :
    ¬ IsGeometricMorphism (nerveMap fstRight.monotone.functor) :=
  not_isGeometricMorphism_of_not_isLeftExact fstRight_hasLeftAdjoint not_isLeftExact_fstLeft

theorem fstRight_not_mem_funGeometric :
    SSet.functionSpaceVertexEquiv BoolPairLocaleNerve BoolLocaleNerve
      (nerveMap fstRight.monotone.functor) ∉
        (funGeometric BoolPairLocaleNerve BoolLocaleNerve).obj (op ⦋0⦌) := by
  rw [functionSpaceVertexEquiv_mem_funGeometric_iff]
  exact not_isGeometricMorphism_fstRight

/-- Edge of `largeCatInfinity.{0}` corresponding to `nerveMap fstRight`. -/
def fstRightCatEdge : largeCatInfinity.{0}.Edge boolPairLocaleVertex boolLocaleVertex :=
  edgeOfFunctor (C := ⟨BoolPairLocaleNerve, inferInstance⟩) (D := ⟨BoolLocaleNerve, inferInstance⟩)
    (nerveMap fstRight.monotone.functor)

/-- Both endpoints of `fstRightCatEdge` lie in `Top^R_0`, yet `fstRightCatEdge` itself does NOT
lie in `Top^R_0` (witnessing that `Top^R_0` is a strict non-full subcategory on `0`-topoi). -/
theorem fstRightCatEdge_not_mem_topR_zero :
    fstRightCatEdge.edge ∉ (topR.{0} 0).obj (op ⦋1⦌) := by
  intro h
  exact not_isGeometricMorphism_fstRight
    ((edgeOfFunctor_mem_topR_iff 0 (C := ⟨BoolPairLocaleNerve, inferInstance⟩)
      (D := ⟨BoolLocaleNerve, inferInstance⟩) (nerveMap fstRight.monotone.functor)).1 h).2.2

/-! ### Part 2: Rank `n = 1` (discrete spaces `Sets = τ≤0 𝒮`) -/

/-- The ∞-category of discrete spaces `τ≤0 𝒮`. -/
abbrev Sets : SSet.{1} := (truncatedObjects 0 spaces.{0}).toSSet

private local instance : (Δ[0] : SSet.{0}).Quasicategory := quasicategory_stdSimplex 0

/-- `Sets` is a `1`-topos (`IsTopos 1`). -/
theorem isTopos_one_sets : IsTopos.{0, 1} 1 Sets := by
  change IsNTopos.{0, 1} 1 Sets
  let e : PresheafAmbient.presheaves.{0, 1} (Δ[0] : SSet.{0}) ≅ spaces.{0} :=
    (uliftFunctorSelfIso.{1} (printedPresheaves _) : _ ≅ printedPresheaves _) ≪≫
      presheaves.pointIso
  let : Sets.Quasicategory := fullSubcategory_quasicategory _
  exact (isNTopos_truncatedPresheaves.{0, 1} (Δ[0] : SSet.{0}) 1).of_categoricalEquivalences
    (categoricalEquivalences.of_isIso (truncatedObjectsIsoOfIso e 0).hom)

/-- The space with two points. -/
abbrev TwoPoints : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj Bool

private theorem not_isHomotopyTruncated_twoPoints : ¬ IsHomotopyTruncated (-1) TwoPoints := by
  intro h
  have h₀ : Subsingleton (ZerothHomotopy |TwoPoints|) := by
    unfold IsHomotopyTruncated at h
    rw [ite_eq_right (by decide : ¬ (-1 : ℤ) ≤ -2)] at h
    exact h.1 (by decide)
  let e := realizationComponentEquiv TwoPoints
  let label : π₀ TwoPoints → Bool := π₀.lift (fun x ↦ x) fun _ _ a ↦
    a.src_eq.symm.trans a.tgt_eq
  exact Bool.false_ne_true (congrArg label
    (e.injective (h₀.elim (e (π₀.mk false)) (e (π₀.mk true)))))

/-- The two-point space as an object of `𝒮`. -/
def twoPoints : spaces.{0} _⦋0⦌ :=
  spaces.ofKan (KanCat.of TwoPoints)

private theorem isTruncatedObject_twoPoints :
    IsTruncatedObject 0 twoPoints ∧ ¬ IsTruncatedObject (-1) twoPoints :=
  ⟨(isTruncatedObject_spaces_iff _ _).2 (isHomotopyTruncated_zero_const Bool),
    fun h ↦ not_isHomotopyTruncated_twoPoints ((isTruncatedObject_spaces_iff _ _).1 h)⟩

theorem not_isTopos_zero_sets : ¬ IsTopos.{0, 1} 0 Sets := by
  intro h
  change IsNTopos.{0, 1} 0 Sets at h
  let x : Sets _⦋0⦌ :=
    ⟨twoPoints, (mem_fullSubcategory_obj_zero _ _).2 isTruncatedObject_twoPoints.1⟩
  exact isTruncatedObject_twoPoints.2
    ((isTruncatedObject_truncatedObjects_iff admitsFiniteColimits_op_spaces x).1
      (h.isTruncatedObject x))

/-- Vertex of `largeCatInfinity.{0}` corresponding to `Sets`. -/
def setsVertex : largeCatInfinity.{0} _⦋0⦌ :=
  catInfinity.vertexEquiv.symm ⟨Sets, fullSubcategory_quasicategory _⟩

theorem setsVertex_mem_topR_one_and_not_zero :
    setsVertex ∈ (topR.{0} 1).obj (op ⦋0⦌) ∧ setsVertex ∉ (topR.{0} 0).obj (op ⦋0⦌) := by
  rw [mem_topR_obj_zero_iff, mem_topR_obj_zero_iff]
  simpa [setsVertex] using ⟨isTopos_one_sets, not_isTopos_zero_sets⟩

/-- Identity on `Sets` gives a geometric morphism in `Fun_*(Sets, Sets)` and an edge of `Top^R_1`. -/
theorem idSets_mem_funGeometric_and_topR_one :
    SSet.functionSpaceVertexEquiv Sets Sets (𝟙 Sets) ∈ (funGeometric Sets Sets).obj (op ⦋0⦌) ∧
    (edgeOfFunctor (C := ⟨Sets, fullSubcategory_quasicategory _⟩)
      (D := ⟨Sets, fullSubcategory_quasicategory _⟩) (𝟙 Sets)).edge ∈
        (topR.{0} 1).obj (op ⦋1⦌) := by
  have : Sets.Quasicategory := fullSubcategory_quasicategory _
  have hid : IsGeometricMorphism (𝟙 Sets) := isGeometricMorphism_id Sets
  exact ⟨(functionSpaceVertexEquiv_mem_funGeometric_iff _).2 hid,
    (edgeOfFunctor_mem_topR_iff 1 (C := ⟨Sets, fullSubcategory_quasicategory _⟩)
      (D := ⟨Sets, fullSubcategory_quasicategory _⟩) (𝟙 Sets)).2
      ⟨isTopos_one_sets, isTopos_one_sets, hid⟩⟩

/-! ### Part 3: Rank `n = ∞` (`𝒮` and its slice `𝒮_{/twoPoints}`) -/

/-- The slice `∞`-topos `𝒮_{/twoPoints}`. -/
abbrev SpacesOverTwoPoints : SSet.{1} :=
  simplicialOvercategory (SSet.const twoPoints : (Δ[0] : SSet.{1}) ⟶ spaces.{0})

theorem isTopos_top_spaces : IsTopos.{0, 1} ⊤ spaces.{0} :=
  isInfinityTopos_spaces.{0}

theorem not_isTopos_zero_spaces : ¬ IsTopos.{0, 1} 0 spaces.{0} :=
  fun h ↦ isTruncatedObject_twoPoints.2 (h.isTruncatedObject twoPoints)

theorem isTopos_top_spacesOverTwoPoints : IsTopos.{0, 1} ⊤ SpacesOverTwoPoints :=
  isInfinityTopos_simplicialOvercategory isInfinityTopos_spaces.{0} twoPoints

/-- Vertex of `largeCatInfinity.{0}` corresponding to `spaces.{0}`. -/
def spacesVertex : largeCatInfinity.{0} _⦋0⦌ :=
  catInfinity.vertexEquiv.symm ⟨spaces.{0}, inferInstance⟩

/-- Vertex of `largeCatInfinity.{0}` corresponding to `SpacesOverTwoPoints`. -/
def spacesOverTwoPointsVertex : largeCatInfinity.{0} _⦋0⦌ :=
  catInfinity.vertexEquiv.symm ⟨SpacesOverTwoPoints, isTopos_top_spacesOverTwoPoints.quasicategory⟩

theorem spacesVertex_mem_topR_top_and_not_zero :
    spacesVertex ∈ (topR.{0} ⊤).obj (op ⦋0⦌) ∧ spacesVertex ∉ (topR.{0} 0).obj (op ⦋0⦌) := by
  rw [mem_topR_obj_zero_iff, mem_topR_obj_zero_iff]
  simpa [spacesVertex] using ⟨isTopos_top_spaces, not_isTopos_zero_spaces⟩

/-- **Positive `n = ∞` witness**: the slice geometric morphism `π_* : 𝒮_{/twoPoints} ⟶ 𝒮`
exists, lies in `Fun_*`, and gives an edge in `Top^R_∞`. -/
theorem exists_slice_geometricMorphism_in_topR_top :
    ∃ (φ : NToposGeometricMorphism.{0, 1} ⊤ SpacesOverTwoPoints spaces.{0}),
      SSet.functionSpaceVertexEquiv SpacesOverTwoPoints spaces.{0} φ.pushforward ∈
        (funGeometric SpacesOverTwoPoints spaces.{0}).obj (op ⦋0⦌) ∧
      ∃ e : largeCatInfinity.{0}.Edge spacesOverTwoPointsVertex spacesVertex,
        e.edge ∈ (topR.{0} ⊤).obj (op ⦋1⦌) := by
  obtain ⟨π, -, -⟩ := isInfinityTopos_spaces.{0}.exists_geometricMorphism_slice twoPoints
  let φ := NToposGeometricMorphism.ofGeometricMorphism π
  let e : largeCatInfinity.{0}.Edge spacesOverTwoPointsVertex spacesVertex :=
    edgeOfFunctor (C := ⟨SpacesOverTwoPoints, isTopos_top_spacesOverTwoPoints.quasicategory⟩)
      (D := ⟨spaces.{0}, inferInstance⟩) φ.pushforward
  refine ⟨φ, (functionSpaceVertexEquiv_mem_funGeometric_iff _).2 φ.isGeometricMorphism, e, ?_⟩
  exact (edgeOfFunctor_mem_topR_iff ⊤
    (C := ⟨SpacesOverTwoPoints, isTopos_top_spacesOverTwoPoints.quasicategory⟩)
    (D := ⟨spaces.{0}, inferInstance⟩) φ.pushforward).2
    ⟨isTopos_top_spacesOverTwoPoints, isTopos_top_spaces, φ.isGeometricMorphism⟩

/-- **Negative `n = ∞` witness**: the slice pullback `π^* : 𝒮 ⟶ 𝒮_{/twoPoints}` admits the
left adjoint `π_! : 𝒮_{/twoPoints} ⟶ 𝒮` (the overcategory projection), yet is NOT a geometric
morphism (neither in `Fun_*` nor an edge of `Top^R_∞`), because `π_!` carries the final object
`id_twoPoints` to `twoPoints`, which is not final in `𝒮`. -/
theorem exists_nonGeometric_rightAdjoint_spaces :
    ∃ (g : spaces.{0} ⟶ SpacesOverTwoPoints),
      IsQuasicategoryLeftAdjoint
        (simplicialOvercategoryProjection (SSet.const twoPoints : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))
        g ∧
      ¬ IsGeometricMorphism g ∧
      SSet.functionSpaceVertexEquiv spaces.{0} SpacesOverTwoPoints g ∉
        (funGeometric spaces.{0} SpacesOverTwoPoints).obj (op ⦋0⦌) ∧
      ∃ e : largeCatInfinity.{0}.Edge spacesVertex spacesOverTwoPointsVertex,
        e.edge ∉ (topR.{0} ⊤).obj (op ⦋1⦌) := by
  obtain ⟨g, -, hg, -, -, -⟩ := isInfinityTopos_spaces.{0}.exists_rightAdjoints_slice twoPoints
  have hnotLex : ¬ IsLeftExact
      (simplicialOvercategoryProjection (SSet.const twoPoints : (Δ[0] : SSet.{1}) ⟶ spaces.{0})) := by
    intro hlex
    have hfinSlice : IsFinal SpacesOverTwoPoints (overcategoryVertex (Edge.id twoPoints)) :=
      isFinal_overcategoryVertex_id twoPoints
    have hfinImg : IsFinal spaces.{0} twoPoints := by
      have h := hlex.isFinal_image hfinSlice
      rwa [simplicialOvercategoryProjection_overcategoryVertex (Edge.id twoPoints)] at h
    have hneg2 : IsTruncatedObject (-2) twoPoints :=
      (isTruncatedObject_neg_two_iff_isFinal twoPoints).2 hfinImg
    exact isTruncatedObject_twoPoints.2
      (hneg2.mono (by decide : (-2 : ℤ) ≤ -1))
  have hnotGeom : ¬ IsGeometricMorphism g :=
    not_isGeometricMorphism_of_not_isLeftExact hg hnotLex
  let e : largeCatInfinity.{0}.Edge spacesVertex spacesOverTwoPointsVertex :=
    edgeOfFunctor (C := ⟨spaces.{0}, inferInstance⟩)
      (D := ⟨SpacesOverTwoPoints, isTopos_top_spacesOverTwoPoints.quasicategory⟩) g
  refine ⟨g, hg, hnotGeom, ?_, e, ?_⟩
  · rwa [functionSpaceVertexEquiv_mem_funGeometric_iff]
  · intro h
    exact hnotGeom ((edgeOfFunctor_mem_topR_iff ⊤
      (C := ⟨spaces.{0}, inferInstance⟩)
      (D := ⟨SpacesOverTwoPoints, isTopos_top_spacesOverTwoPoints.quasicategory⟩) g).1 h).2.2

end

end HigherToposTheoryExamples.NToposGeometricMorphisms
