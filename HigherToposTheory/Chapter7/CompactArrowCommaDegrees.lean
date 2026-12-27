module

public import HigherToposTheory.Chapter7.CompactArrowCommaCore
public import HigherToposTheory.Chapter3.LeftFibrationCotensor
import all HigherToposTheory.Chapter3.LeftFibrationCotensor
import all HigherToposTheory.Chapter6.ClassifyingObjectCharacterization.Core
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter1.RealizedKanComparison
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter3.MarkedCartesianMaps
import HigherToposTheory.Chapter4.Necklaces
import HigherToposTheory.Chapter6.FunctorFamilies
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.InternalHomPushout

/-!
# Coherent spaces of diagrams in the compact comma

The relative cotensor keeps the original base fixed across a shape. Its Cartesian edges
give a right fibration of cores of diagrams in the original strict fibres. Shape maps
act by literal precomposition over the original base.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (snd)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe v u

namespace HigherToposTheory

noncomputable section

variable {E B : SSet.{v}}

/-- Forget the constant-base constraint and retain the underlying family of diagrams. -/
abbrev relativeDiagramForgetBase (p : E ⟶ B) (K : SSet.{v}) :
    leftFibrationCotensor p K ⟶ (ihom K).obj E :=
  pullback.fst ((ihom K).map p) (curry (snd K B))

/-- Relative diagrams in a Cartesian fibration form a Cartesian fibration over the same base. -/
theorem isCartesianFibration_relativeDiagrams {p : E ⟶ B} (hp : IsCartesianFibration p)
    (K : SSet.{v}) : IsCartesianFibration (leftFibrationCotensorProjection p K) :=
  isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
    (isCartesianFibration_ihom_map hp K)

/-- A family of diagrams is Cartesian exactly when its evaluation at each shape vertex is. -/
theorem isCartesianEdge_relativeDiagrams_iff {p : E ⟶ B} (hp : IsCartesianFibration p)
    (K : SSet.{v}) (e : Δ[1] ⟶ leftFibrationCotensor p K) :
    IsCartesianEdge (leftFibrationCotensorProjection p K) e ↔
      ∀ k : K _⦋0⦌, IsCartesianEdge p (e ≫ relativeDiagramForgetBase p K ≫ evalAtVertex k E) := by
  rw [(isCartesianFibration_ihom_map hp K).isCartesianEdge_iff_of_isPullback
    (IsPullback.of_hasPullback _ _) e, isCartesianEdge_ihom_map_iff hp K]
  simp only [Category.assoc]

/-- The right-fibration model of the cores of diagrams in the fibres of `p`. -/
abbrev relativeDiagramCore (p : E ⟶ B) (K : SSet.{v}) : SSet.{v} :=
  (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p K)).toSSet

/-- The original parameter of a family of diagrams. -/
abbrev relativeDiagramCoreBase (p : E ⟶ B) (K : SSet.{v}) :
    relativeDiagramCore p K ⟶ B :=
  (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p K)).ι ≫
    leftFibrationCotensorProjection p K

theorem isRightFibration_relativeDiagramCoreBase {p : E ⟶ B} (hp : IsCartesianFibration p)
    (K : SSet.{v}) : IsRightFibration (relativeDiagramCoreBase p K) :=
  (isCartesianFibration_relativeDiagrams hp K).isRightFibration_cartesianEdgeSubcomplex

/-- The strict fibre is the maximal groupoid of the actual diagram category of the original
strict fibre. -/
def relativeDiagramCoreFiberIso [B.Quasicategory] {p : E ⟶ B} (hp : IsCartesianFibration p)
    (K : SSet.{v}) (b : Δ[0] ⟶ B) :
    pullback (relativeDiagramCoreBase p K) b ≅
      (equivalenceCore ((ihom K).obj (pullback p b)) : SSet.{v}) :=
  cartesianEdgeFiberIsoCore (isCartesianFibration_relativeDiagrams hp K) b ≪≫
    equivalenceCoreFunctor.mapIso (leftFibrationCotensorFibreIso p K b)

/-- Restricting the shape of a relative diagram precomposes its underlying diagram. -/
@[reassoc]
theorem leftFibrationCotensorMap_relativeDiagramForgetBase (p : E ⟶ B)
    {K L : SSet.{v}} (a : K ⟶ L) :
    leftFibrationCotensorMap p a ≫ relativeDiagramForgetBase p K =
      relativeDiagramForgetBase p L ≫ (pre a).app E :=
  leftFibrationCotensorMap_fst p a

private theorem isCartesianEdge_diagramRestrict {p : E ⟶ B} (hp : IsCartesianFibration p)
    {K L : SSet.{v}} (a : K ⟶ L) (e : Δ[1] ⟶ leftFibrationCotensor p L)
    (he : IsCartesianEdge (leftFibrationCotensorProjection p L) e) :
    IsCartesianEdge (leftFibrationCotensorProjection p K) (e ≫ leftFibrationCotensorMap p a) := by
  apply (isCartesianEdge_relativeDiagrams_iff hp K _).2
  intro k
  rw [Category.assoc, leftFibrationCotensorMap_relativeDiagramForgetBase_assoc,
    SliceClassification.pre_evaluation]
  exact (isCartesianEdge_relativeDiagrams_iff hp L e).1 he _

private def cartesianCoreMap {E' : SSet.{v}} {p : E ⟶ B} {q : E' ⟶ B}
    (f : E ⟶ E') (hf : ∀ e : Δ[1] ⟶ E, IsCartesianEdge p e → IsCartesianEdge q (e ≫ f)) :
    (cartesianEdgeSubcomplex p : SSet.{v}) ⟶ (cartesianEdgeSubcomplex q : SSet.{v}) :=
  Subcomplex.lift ((cartesianEdgeSubcomplex p).ι ≫ f) (by
    rintro n _ ⟨s, rfl⟩ j
    rw [← SSet.yonedaEquiv_symm_comp, ← Category.assoc, ← Category.assoc]
    exact hf _ (isCartesianEdge_comp_cartesianEdgeSubcomplex_ι (j ≫ SSet.yonedaEquiv.symm s)))

@[reassoc]
private theorem cartesianCoreMap_ι {E' : SSet.{v}} {p : E ⟶ B} {q : E' ⟶ B}
    (f : E ⟶ E') (hf : ∀ e : Δ[1] ⟶ E, IsCartesianEdge p e → IsCartesianEdge q (e ≫ f)) :
    cartesianCoreMap f hf ≫ (cartesianEdgeSubcomplex q).ι =
      (cartesianEdgeSubcomplex p).ι ≫ f :=
  Subcomplex.lift_ι _ _

/-- Restriction along a shape map, on the Cartesian families of diagrams. -/
def relativeDiagramCoreRestrict {p : E ⟶ B} (hp : IsCartesianFibration p)
    {K L : SSet.{v}} (a : K ⟶ L) : relativeDiagramCore p L ⟶ relativeDiagramCore p K :=
  cartesianCoreMap (leftFibrationCotensorMap p a) (isCartesianEdge_diagramRestrict hp a)

/-- The underlying map of families is the literal precomposition map of the original cotensor. -/
@[reassoc (attr := simp)]
theorem relativeDiagramCoreRestrict_ι {p : E ⟶ B} (hp : IsCartesianFibration p)
    {K L : SSet.{v}} (a : K ⟶ L) :
    relativeDiagramCoreRestrict hp a ≫
      (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p K)).ι =
    (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p L)).ι ≫
      leftFibrationCotensorMap p a :=
  cartesianCoreMap_ι _ _

@[reassoc (attr := simp)]
theorem relativeDiagramCoreRestrict_base {p : E ⟶ B} (hp : IsCartesianFibration p)
    {K L : SSet.{v}} (a : K ⟶ L) :
    relativeDiagramCoreRestrict hp a ≫ relativeDiagramCoreBase p K =
      relativeDiagramCoreBase p L := by
  rw [relativeDiagramCoreBase, ← Category.assoc, relativeDiagramCoreRestrict_ι,
    Category.assoc, leftFibrationCotensorMap_projection]

@[simp]
theorem relativeDiagramCoreRestrict_id {p : E ⟶ B} (hp : IsCartesianFibration p)
    (K : SSet.{v}) : relativeDiagramCoreRestrict hp (𝟙 K) = 𝟙 (relativeDiagramCore p K) := by
  apply (cancel_mono (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p K)).ι).1
  rw [relativeDiagramCoreRestrict_ι, Category.id_comp]
  have h : leftFibrationCotensorMap p (𝟙 K) = 𝟙 _ := by
    apply pullback.hom_ext
    · change leftFibrationCotensorMap p (𝟙 K) ≫ relativeDiagramForgetBase p K = _
      rw [leftFibrationCotensorMap_relativeDiagramForgetBase, pre_id, NatTrans.id_app,
        Category.comp_id, Category.id_comp]
    · exact (leftFibrationCotensorMap_projection p (𝟙 K)).trans (Category.id_comp _).symm
  rw [h, Category.comp_id]

@[simp]
theorem relativeDiagramCoreRestrict_comp {p : E ⟶ B} (hp : IsCartesianFibration p)
    {K L M : SSet.{v}} (a : K ⟶ L) (b : L ⟶ M) :
    relativeDiagramCoreRestrict hp (a ≫ b) =
      relativeDiagramCoreRestrict hp b ≫ relativeDiagramCoreRestrict hp a := by
  apply (cancel_mono (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p K)).ι).1
  rw [relativeDiagramCoreRestrict_ι, Category.assoc, relativeDiagramCoreRestrict_ι,
    relativeDiagramCoreRestrict_ι_assoc]
  congr 1
  apply pullback.hom_ext
  · change leftFibrationCotensorMap p (a ≫ b) ≫ relativeDiagramForgetBase p K =
      (leftFibrationCotensorMap p b ≫ leftFibrationCotensorMap p a) ≫ relativeDiagramForgetBase p K
    rw [leftFibrationCotensorMap_relativeDiagramForgetBase, Category.assoc,
      leftFibrationCotensorMap_relativeDiagramForgetBase,
      leftFibrationCotensorMap_relativeDiagramForgetBase_assoc, pre_map, NatTrans.comp_app]
  · rw [leftFibrationCotensorMap_projection, Category.assoc, leftFibrationCotensorMap_projection,
      leftFibrationCotensorMap_projection]

/-- The restriction maps assemble over the original base, including their identities
and composition. -/
@[expose] def relativeDiagramCores {p : E ⟶ B} (hp : IsCartesianFibration p) :
    (SSet.{v})ᵒᵖ ⥤ Over B where
  obj K := Over.mk (relativeDiagramCoreBase p K.unop)
  map a := Over.homMk (relativeDiagramCoreRestrict hp a.unop) (relativeDiagramCoreRestrict_base hp _)
  map_id K := by
    apply Over.OverMorphism.ext
    exact relativeDiagramCoreRestrict_id hp K.unop
  map_comp a b := by
    apply Over.OverMorphism.ext
    exact relativeDiagramCoreRestrict_comp hp b.unop a.unop

@[reassoc]
private theorem coreFiber_hom_fst [B.Quasicategory] {p : E ⟶ B}
    (hp : IsCartesianFibration p) (b : Δ[0] ⟶ B) :
    (cartesianEdgeFiberIsoCore hp b).hom ≫ (equivalenceCore (pullback p b)).ι ≫
        pullback.fst p b =
      pullback.fst ((cartesianEdgeSubcomplex p).ι ≫ p) b ≫ (cartesianEdgeSubcomplex p).ι := by
  let : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  let : (pullback ((cartesianEdgeSubcomplex p).ι ≫ p) b).KanComplex :=
    kanComplex_pullback_of_rightFibrations _
      ((isRightFibration_iff_rightFibrations _).1 hp.isRightFibration_cartesianEdgeSubcomplex) b
  let h := equivalenceCoreLiftEquiv
    (pullback ((cartesianEdgeSubcomplex p).ι ≫ p) b) (pullback p b)
  let j : pullback ((cartesianEdgeSubcomplex p).ι ≫ p) b ⟶ pullback p b :=
    pullback.lift (pullback.fst _ _ ≫ (cartesianEdgeSubcomplex p).ι) (pullback.snd _ _)
      (by rw [Category.assoc]; exact pullback.condition)
  change h.symm j ≫ (equivalenceCore (pullback p b)).ι ≫ pullback.fst p b = _
  have hj : h.symm j ≫ (equivalenceCore (pullback p b)).ι = j := h.apply_symm_apply j
  rw [← Category.assoc, hj]
  exact pullback.lift_fst _ _ _

@[reassoc]
private theorem relativeDiagramCoreFiberIso_hom_fst [B.Quasicategory] {p : E ⟶ B}
    (hp : IsCartesianFibration p) (K : SSet.{v}) (b : Δ[0] ⟶ B) :
    (relativeDiagramCoreFiberIso hp K b).hom ≫
        (equivalenceCore ((ihom K).obj (pullback p b))).ι ≫ (ihom K).map (pullback.fst p b) =
      pullback.fst (relativeDiagramCoreBase p K) b ≫
        (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p K)).ι ≫ relativeDiagramForgetBase p K := by
  change ((cartesianEdgeFiberIsoCore (isCartesianFibration_relativeDiagrams hp K) b).hom ≫
    equivalenceCoreMap (leftFibrationCotensorFibreIso p K b).hom) ≫ _ ≫ _ = _
  rw [Category.assoc, equivalenceCoreMap_ι_assoc,
    leftFibrationCotensorFibreIso_hom_fst, coreFiber_hom_fst_assoc]

/-- On the original strict fibre, every shape map acts by the actual
precomposition on coherent diagrams, after taking their equivalence cores. -/
theorem relativeDiagramCoreFiberIso_restrict [B.Quasicategory] {p : E ⟶ B}
    (hp : IsCartesianFibration p) {K L : SSet.{v}} (a : K ⟶ L) (b : Δ[0] ⟶ B) :
    baseChangeMap (relativeDiagramCoreRestrict_base hp a) b ≫
        (relativeDiagramCoreFiberIso hp K b).hom =
      (relativeDiagramCoreFiberIso hp L b).hom ≫
        equivalenceCoreMap ((pre a).app (pullback p b)) := by
  let : Mono b := stdSimplex.isTerminalObj₀.mono_from b
  apply (cancel_mono ((equivalenceCore ((ihom K).obj (pullback p b))).ι ≫
    (ihom K).map (pullback.fst p b))).1
  simp only [Category.assoc, relativeDiagramCoreFiberIso_hom_fst, baseChangeMap_fst_assoc,
    relativeDiagramCoreRestrict_ι_assoc, leftFibrationCotensorMap_relativeDiagramForgetBase,
    equivalenceCoreMap_ι_assoc]
  rw [← (pre a).naturality (pullback.fst p b), ← Category.assoc (equivalenceCore _).ι,
    ← Category.assoc (relativeDiagramCoreFiberIso hp L b).hom,
    relativeDiagramCoreFiberIso_hom_fst]
  simp only [Category.assoc]

/-- Inner anodyne shape restriction is a weak equivalence on the actual strict
fibres of the diagram core. -/
theorem simplicialGeometricWeakEquivalences_relativeDiagramCoreRestrict [B.Quasicategory]
    {p : E ⟶ B} (hp : IsCartesianFibration p) {K L : SSet.{v}} {a : K ⟶ L}
    (ha : innerAnodyneExtensions a) (b : Δ[0] ⟶ B) :
    simplicialGeometricWeakEquivalences (baseChangeMap (relativeDiagramCoreRestrict_base hp a) b) := by
  let Q := pullback p b
  let : InnerFibration p := hp.innerFibration
  let : Q.Quasicategory := quasicategory_of_innerFibration (pullback.snd p b)
  let : ((ihom L).obj Q).Quasicategory := quasicategory_ihom L Q
  let : ((ihom K).obj Q).Quasicategory := quasicategory_ihom K Q
  have hcat := (categoricalEquivalences_iff_pre a).1
    (SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions ha).categoricalEquivalences Q
  have hcore : simplicialGeometricWeakEquivalences (equivalenceCoreMap ((pre a).app Q)) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hcat)
  let f := baseChangeMap (relativeDiagramCoreRestrict_base hp a) b
  let i := (relativeDiagramCoreFiberIso hp K b).hom
  let j := (relativeDiagramCoreFiberIso hp L b).hom
  apply simplicialGeometricWeakEquivalences.of_postcomp f i
    (simplicialGeometricWeakEquivalences.of_isIso i)
  rw [relativeDiagramCoreFiberIso_restrict]
  exact simplicialGeometricWeakEquivalences.comp_mem j _
    (simplicialGeometricWeakEquivalences.of_isIso j) hcore

private def necklaceAt (L : List ℕ) {n : ℕ} (h : L.sum = n) : (Δ[n] : SSet.{v}).Subcomplex :=
  h ▸ necklaceSubcomplex.{v} L

private theorem innerAnodyneExtensions_necklaceAt (L : List ℕ) {n : ℕ} (h : L.sum = n) :
    innerAnodyneExtensions (necklaceAt.{v} L h).ι := by
  subst n
  exact innerAnodyneExtensions_necklaceSubcomplex_ι L

/-- The actual core of diagrams on a shape pushout is obtained by gluing the
corresponding cores of diagrams on the two shapes. The comparison maps are restrictions. -/
theorem isPullback_relativeDiagramFiberCores_of_isPushout [B.Quasicategory]
    {p : E ⟶ B} (hp : IsCartesianFibration p) (b : Δ[0] ⟶ B)
    {K L M N : SSet.{v}} {f : K ⟶ L} {g : K ⟶ M} {i : L ⟶ N} {j : M ⟶ N}
    (h : IsPushout f g i j) [Mono g] :
    let Q := pullback p b
    IsPullback (equivalenceCoreMap ((pre i).app Q)) (equivalenceCoreMap ((pre j).app Q))
      (equivalenceCoreMap ((pre f).app Q)) (equivalenceCoreMap ((pre g).app Q)) := by
  let Q := pullback p b
  let : InnerFibration p := hp.innerFibration
  let : Q.Quasicategory := quasicategory_of_innerFibration (pullback.snd p b)
  let : ((ihom L).obj Q).Quasicategory := quasicategory_ihom L Q
  let : ((ihom K).obj Q).Quasicategory := quasicategory_ihom K Q
  exact isPullback_equivalenceCoreMap_of_quasicategoryIsofibrations
    (isPullback_pre_of_isPushout h Q) (quasicategoryIsofibrations_pre_of_mono g Q)

/-- At each gluing vertex the core of the necklace diagrams is the strict pullback of
the core of diagrams on the first edge and the core of diagrams on the remaining spine. -/
theorem isPullback_compactArrowCommaSpineCores {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (F : Y _⦋0⦌) (b : Δ[0] ⟶ Y) (n : ℕ) :
    let L := List.replicate n 1
    let Q := pullback (compactArrowPointCommaBase Y F) b
    IsPullback (equivalenceCoreMap ((pre (necklaceHead 1 L)).app Q))
      (equivalenceCoreMap ((pre (necklaceTail 1 L)).app Q))
      (equivalenceCoreMap ((pre (SSet.const
        (stdSimplex.obj₀Equiv.symm (Fin.last 1)) : Δ[0] ⟶ Δ[1])).app Q))
      (equivalenceCoreMap ((pre (SSet.const (necklaceSubcomplexSrc L) :
        Δ[0] ⟶ (necklaceSubcomplex L : SSet.{u + 1}))).app Q)) := by
  let L := List.replicate n 1
  let g : (Δ[0] : SSet.{u + 1}) ⟶ (necklaceSubcomplex L : SSet.{u + 1}) :=
    SSet.const (necklaceSubcomplexSrc L)
  let : Mono g := stdSimplex.isTerminalObj₀.mono_from g
  exact isPullback_relativeDiagramFiberCores_of_isPushout
    (isCartesianFibration_compactArrowPointCommaBase hY F) b (isPushout_necklaceSubcomplex_cons 1 L)

/-- The spine of the standard simplex is the necklace of its consecutive edges. -/
def compactCommaSpine (n : ℕ) : (Δ[n] : SSet.{v}).Subcomplex :=
  necklaceAt (List.replicate n 1) (by simp)

private theorem necklaceAt_toSSet (L : List ℕ) {n : ℕ} (h : L.sum = n) :
    (necklaceAt.{v} L h : SSet.{v}) = (necklaceSubcomplex L : SSet.{v}) := by
  subst n
  rfl

private theorem necklaceAt_ι (L : List ℕ) {n : ℕ} (h : L.sum = n) :
    eqToHom (necklaceAt_toSSet.{v} L h).symm ≫ (necklaceAt L h).ι =
      (necklaceSubcomplex L).ι ≫ eqToHom (congrArg (fun k : ℕ ↦ (Δ[k] : SSet.{v})) h) := by
  subst n
  change 𝟙 _ ≫ (necklaceSubcomplex L).ι = (necklaceSubcomplex L).ι ≫ 𝟙 _
  simp

/-- The underlying simplicial set of the spine is the necklace of unit beads. -/
theorem compactCommaSpine_eq_necklaceSubcomplex (n : ℕ) :
    (compactCommaSpine.{v} n : SSet.{v}) =
      (necklaceSubcomplex (List.replicate n 1) : SSet.{v}) :=
  necklaceAt_toSSet _ _

/-- The canonical transport identifies the spine inclusion with the necklace inclusion,
with the ambient simplex reindexed by the sum of the bead lengths. -/
theorem compactCommaSpine_necklaceSubcomplex_ι (n : ℕ) :
    eqToHom (compactCommaSpine_eq_necklaceSubcomplex.{v} n).symm ≫ (compactCommaSpine n).ι =
      (necklaceSubcomplex (List.replicate n 1)).ι ≫
        eqToHom (congrArg (fun k : ℕ ↦ (Δ[k] : SSet.{v}))
          (show (List.replicate n 1).sum = n by simp)) :=
  necklaceAt_ι _ _

private def cartesianCoreSliceIso {E' : SSet.{v}} {p : E ⟶ B} {q : E' ⟶ B}
    (i : Over.mk p ≅ Over.mk q) :
    Over.mk ((cartesianEdgeSubcomplex p).ι ≫ p) ≅ Over.mk ((cartesianEdgeSubcomplex q).ι ≫ q) :=
  Over.isoMk
    { hom := cartesianCoreMap i.hom.left (HigherToposTheory.MarkedSSet.isCartesianEdge_iso_hom i)
      inv := cartesianCoreMap i.inv.left (HigherToposTheory.MarkedSSet.isCartesianEdge_iso_hom i.symm)
      hom_inv_id := by
        apply (cancel_mono (cartesianEdgeSubcomplex p).ι).1
        have h := congrArg Over.Hom.left i.hom_inv_id
        simp only [Over.comp_left, Over.id_left] at h
        rw [Category.assoc, cartesianCoreMap_ι, cartesianCoreMap_ι_assoc, h]
        change (cartesianEdgeSubcomplex p).ι ≫ 𝟙 E = 𝟙 _ ≫ (cartesianEdgeSubcomplex p).ι
        simp only [Category.comp_id, Category.id_comp]
      inv_hom_id := by
        apply (cancel_mono (cartesianEdgeSubcomplex q).ι).1
        have h := congrArg Over.Hom.left i.inv_hom_id
        simp only [Over.comp_left, Over.id_left] at h
        rw [Category.assoc, cartesianCoreMap_ι, cartesianCoreMap_ι_assoc, h]
        change (cartesianEdgeSubcomplex q).ι ≫ 𝟙 E' = 𝟙 _ ≫ (cartesianEdgeSubcomplex q).ι
        simp only [Category.comp_id, Category.id_comp] }
    (by
      change cartesianCoreMap i.hom.left (HigherToposTheory.MarkedSSet.isCartesianEdge_iso_hom i) ≫
        (cartesianEdgeSubcomplex q).ι ≫ q = (cartesianEdgeSubcomplex p).ι ≫ p
      rw [cartesianCoreMap_ι_assoc]
      exact congrArg ((cartesianEdgeSubcomplex p).ι ≫ ·)
        (show i.hom.left ≫ q = p from Over.w i.hom))

private theorem constantPoint_eval (B : SSet.{v}) :
    curry (snd (Δ[0] : SSet.{v}) B) ≫ pointCotensorNatIso.hom.app B = 𝟙 B := by
  rw [pointCotensorNatIso_hom_app]
  change curry (snd (Δ[0] : SSet.{v}) B) ≫
    evalAtVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) B = _
  rw [comp_evalAtVertex, uncurry_curry, CartesianMonoidalCategory.lift_snd]

private def relativeDiagramPointIso (p : E ⟶ B) :
    Over.mk (leftFibrationCotensorProjection p (Δ[0] : SSet.{v})) ≅ Over.mk p := by
  let d := curry (snd (Δ[0] : SSet.{v}) B)
  have hd : d = pointCotensorNatIso.inv.app B := by
    apply (cancel_mono (pointCotensorNatIso.hom.app B)).1
    exact (constantPoint_eval B).trans (pointCotensorNatIso.app B).inv_hom_id.symm
  let : IsIso d := hd.symm ▸ inferInstance
  let : IsIso (relativeDiagramForgetBase p (Δ[0] : SSet.{v})) :=
    inferInstanceAs (IsIso (pullback.fst ((ihom Δ[0]).map p) d))
  refine Over.isoMk (asIso (relativeDiagramForgetBase p (Δ[0] : SSet.{v}) ≫ pointCotensorNatIso.hom.app E)) ?_
  change (relativeDiagramForgetBase p (Δ[0] : SSet.{v}) ≫ pointCotensorNatIso.hom.app E) ≫ p = _
  have hNat := pointCotensorNatIso.hom.naturality p
  change (ihom (Δ[0] : SSet.{v})).map p ≫ pointCotensorNatIso.hom.app B =
    pointCotensorNatIso.hom.app E ≫ p at hNat
  rw [Category.assoc, ← hNat, ← Category.assoc,
    show relativeDiagramForgetBase p (Δ[0] : SSet.{v}) ≫ (ihom Δ[0]).map p =
      leftFibrationCotensorProjection p (Δ[0] : SSet.{v}) ≫ d from pullback.condition,
    Category.assoc, constantPoint_eval, Category.comp_id]
  rfl

/-- The point-shaped core comparison is an isomorphism over the whole original base. -/
def relativeDiagramCorePointIso (p : E ⟶ B) :
    Over.mk (relativeDiagramCoreBase p (Δ[0] : SSet.{v})) ≅
      Over.mk ((cartesianEdgeSubcomplex p).ι ≫ p) :=
  cartesianCoreSliceIso (relativeDiagramPointIso p)

/-- The point comparison evaluates the underlying diagram at the vertex of the point. -/
@[reassoc]
theorem relativeDiagramCorePointIso_hom_ι (p : E ⟶ B) :
    (relativeDiagramCorePointIso p).hom.left ≫ (cartesianEdgeSubcomplex p).ι =
      (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p Δ[0])).ι ≫
        relativeDiagramForgetBase p Δ[0] ≫
          evalAtVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) E := by
  have h : pointCotensorNatIso.hom.app E =
      evalAtVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) E :=
    pointCotensorNatIso_hom_app E
  rw [← h]
  exact cartesianCoreMap_ι _ (MarkedSSet.isCartesianEdge_iso_hom (relativeDiagramPointIso p))

/-- In each simplicial degree the total space records a chain in the same strict compact comma,
and only Cartesian changes of parameter. -/
@[expose] def compactArrowCommaDegrees {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (F : Y _⦋0⦌) :
    SimplexCategoryᵒᵖ ⥤ Over Y :=
  stdSimplex.op ⋙ relativeDiagramCores (isCartesianFibration_compactArrowPointCommaBase hY F)

/-- Degree zero is the exact compact comma core used to construct the exponential
representative. The comparison is over the parameter topos. -/
def compactArrowCommaDegreeZeroIso {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (F : Y _⦋0⦌) :
    (compactArrowCommaDegrees hY F).obj (op ⦋0⦌) ≅ Over.mk (compactArrowCommaCoreBase F) :=
  relativeDiagramCorePointIso (compactArrowPointCommaBase Y F)

/-- The degree-zero comparison is evaluation of the point-shaped diagrams. -/
theorem compactArrowCommaDegreeZeroIso_eq {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (F : Y _⦋0⦌) :
    compactArrowCommaDegreeZeroIso hY F =
      relativeDiagramCorePointIso (compactArrowPointCommaBase Y F) := by
  unfold compactArrowCommaDegreeZeroIso
  rfl

/-- At any parameter the given degree is the core of the actual chains in the original strict
compact comma. -/
def compactArrowCommaDegreeFiberIso {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (F U : Y _⦋0⦌) (n : SimplexCategory) :
    pullback ((compactArrowCommaDegrees hY F).obj (op n)).hom (SSet.const U : Δ[0] ⟶ Y) ≅
      (equivalenceCore ((ihom (stdSimplex.obj n)).obj (pullback
        (compactArrowPointCommaBase Y F) (SSet.const (X := Δ[0]) U))) : SSet.{u + 1}) :=
  relativeDiagramCoreFiberIso (isCartesianFibration_compactArrowPointCommaBase hY F)
    (stdSimplex.obj n) (SSet.const U)

/-- The degree fibre comparison is the relative diagram core comparison at that simplex. -/
theorem compactArrowCommaDegreeFiberIso_eq {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (F U : Y _⦋0⦌) (n : SimplexCategory) :
    compactArrowCommaDegreeFiberIso hY F U n =
      relativeDiagramCoreFiberIso (isCartesianFibration_compactArrowPointCommaBase hY F)
        (stdSimplex.obj n) (SSet.const U) := by
  unfold compactArrowCommaDegreeFiberIso
  rfl

/-- The Segal map is restriction of the original chain to its consecutive edges.
This is the comparison in the original parameter base, with no choices of composites. -/
def compactArrowCommaSegalRestriction {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (F : Y _⦋0⦌) (n : ℕ) :
    (compactArrowCommaDegrees hY F).obj (op ⦋n⦌) ⟶
      (relativeDiagramCores (isCartesianFibration_compactArrowPointCommaBase hY F)).obj
        (op (compactCommaSpine.{u + 1} n : SSet.{u + 1})) :=
  (relativeDiagramCores (isCartesianFibration_compactArrowPointCommaBase hY F)).map
    (compactCommaSpine.{u + 1} n).ι.op

/-- The Segal restriction is the map induced by the spine inclusion. -/
theorem compactArrowCommaSegalRestriction_eq {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (F : Y _⦋0⦌) (n : ℕ) :
    compactArrowCommaSegalRestriction hY F n =
      (relativeDiagramCores (isCartesianFibration_compactArrowPointCommaBase hY F)).map
        (compactCommaSpine.{u + 1} n).ι.op := by
  unfold compactArrowCommaSegalRestriction
  rfl

/-- Segal restriction is a geometric weak equivalence at every original parameter. -/
theorem simplicialGeometricWeakEquivalences_compactArrowCommaSegalRestriction
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    (F : Y _⦋0⦌) (n : ℕ) (b : Δ[0] ⟶ Y) :
    simplicialGeometricWeakEquivalences
      (baseChangeMap (Over.w (compactArrowCommaSegalRestriction hY F n)) b) :=
  simplicialGeometricWeakEquivalences_relativeDiagramCoreRestrict
    (isCartesianFibration_compactArrowPointCommaBase hY F)
      (innerAnodyneExtensions_necklaceAt (List.replicate n 1) (by simp)) b

/-- Actual Segal restriction induces an equivalence on section spaces over every
simplicial parameter probe in the original base. -/
theorem rightFibrationSectionEquivalence_compactArrowCommaSegalRestriction
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    (F : Y _⦋0⦌) (n : ℕ) :
    RightFibrationSectionEquivalence (compactArrowCommaSegalRestriction hY F n) := by
  let hp := isCartesianFibration_compactArrowPointCommaBase hY F
  let P := (compactArrowCommaDegrees hY F).obj (op ⦋n⦌)
  let Q := (relativeDiagramCores hp).obj
    (op (compactCommaSpine.{u + 1} n : SSet.{u + 1}))
  let f : P ⟶ Q := compactArrowCommaSegalRestriction hY F n
  have hP : rightFibrations P.hom :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_relativeDiagramCoreBase hp _)
  have hQ : rightFibrations Q.hom :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_relativeDiagramCoreBase hp _)
  apply ((rightFibrationPointwiseEquivalence_tfae f hP hQ).out 1 3).1
  intro b
  let : (Δ[0] : SSet.{u + 1}).KanComplex := kanComplex_standardPoint
  let : (pullback P.hom b).KanComplex := kanComplex_pullback_of_rightFibrations _ hP b
  let : (pullback Q.hom b).KanComplex := kanComplex_pullback_of_rightFibrations _ hQ b
  change HasSimplicialHomotopyInverse (vertexFiberMap P.hom Q.hom f.left f.w b)
  have hf : vertexFiberMap P.hom Q.hom f.left f.w b = baseChangeMap (Over.w f) b := by
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans (baseChangeMap_fst _ _).symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hf]
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    (isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      (simplicialGeometricWeakEquivalences_compactArrowCommaSegalRestriction hY F n b))

end

end HigherToposTheory
