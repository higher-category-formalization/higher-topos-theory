module

public import HigherToposTheory.Chapter6.SpacesSliceMappingReflection
public import HigherToposTheory.Chapter6.RealizationConnectivityCells
import all HigherToposTheory.Chapter6.RealizationConnectivityCriterion
import HigherToposTheory.Chapter2.TruncatedKanSimplexExtensions
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import all HigherToposTheory.Chapter1.CubicalBoundaryLifting
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# Relative coskeleta as test objects in spaces (Hub #3459)

For the mapping test of HTT Corollary 6.5.1.14, use the relative `n`-coskeleton
of a Kan fibration. The unit preserves simplices through degree `n`, while
the projection has `(n-1)`-truncated fibers. In particular, the critical horns
of dimension `n+1` lift by first gluing their `n`-faces in the original object.
Applying the reflected mapping test to this projection recovers all boundary
lifts through degree `n` for a Kan fibration replacement.
-/

public section

noncomputable section

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet
open HigherToposTheory.RealizationConnectivity
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.SpacesSliceMapping

variable {X Y : SSet.{u}} (q : X ⟶ Y) (n : ℕ)

/-- Pull the absolute coskeleton back to the original base. -/
abbrev relativeCosk := pullback ((cosk n).map q) ((coskAdj n).unit.app Y)

/-- Projection to the base, not to its coskeleton. -/
def relativeCoskProj : relativeCosk q n ⟶ Y := pullback.snd _ _

/-- The comparison over `Y` given by naturality of the absolute unit. -/
def relativeCoskUnit : X ⟶ relativeCosk q n :=
  pullback.lift ((coskAdj n).unit.app X) q ((coskAdj n).unit.naturality q).symm

@[reassoc (attr := simp)]
theorem relativeCoskUnit_proj : relativeCoskUnit q n ≫ relativeCoskProj q n = q :=
  pullback.lift_snd _ _ _

private theorem absoluteUnit_iso (A : SSet.{u}) (d : ℕ) (hd : d ≤ n) :
    IsIso (((coskAdj n).unit.app A).app (op ⦋d⦌)) := by
  have h : IsIso ((truncation n).map ((coskAdj n).unit.app A)) := by
    apply (isIso_comp_right_iff _ ((coskAdj n).counit.app _)).1
    rw [(coskAdj n).left_triangle_components A]
    exact ⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩
  exact (NatTrans.isIso_iff_isIso_app _).1 h (op ⟨⦋d⦌, hd⟩)

/-- The actual unit is invertible in each degree at most `n`. -/
theorem relativeCoskUnit_iso (d : ℕ) (hd : d ≤ n) :
    IsIso ((relativeCoskUnit q n).app (op ⦋d⦌)) := by
  let r := pullback.fst ((cosk n).map q) ((coskAdj n).unit.app Y)
  have hr : IsIso (r.app (op ⦋d⦌)) :=
    ((IsPullback.of_hasPullback ((cosk n).map q) ((coskAdj n).unit.app Y)).map
      ((evaluation _ _).obj (op ⦋d⦌))).isIso_fst_of_isIso (absoluteUnit_iso n Y d hd)
  apply (isIso_comp_right_iff _ (r.app (op ⦋d⦌))).1
  rw [← NatTrans.comp_app, show relativeCoskUnit q n ≫ r = (coskAdj n).unit.app X from
    pullback.lift_fst _ _ _]
  exact absoluteUnit_iso n X d hd

/-- Any probe invisible upon restriction to low degrees lifts against the projection. -/
theorem relativeCoskProj_lifts {A B : SSet.{u}} (i : A ⟶ B)
    (hi : IsIso ((truncation n).map i)) : HasLiftingProperty i (relativeCoskProj q n) := by
  have h : HasLiftingProperty i ((cosk n).map q) :=
    ((coskAdj n).hasLiftingProperty_iff i ((truncation n).map q)).1 inferInstance
  constructor
  intro a b sq
  let r := pullback.fst ((cosk n).map q) ((coskAdj n).unit.app Y)
  have s : CommSq (a ≫ r) i ((cosk n).map q) (b ≫ (coskAdj n).unit.app Y) := by
    constructor
    rw [Category.assoc, show r ≫ _ = relativeCoskProj q n ≫ _ from pullback.condition,
      ← Category.assoc, sq.w, Category.assoc]
  refine ⟨⟨pullback.lift s.lift b s.fac_right, ?_, pullback.lift_snd _ _ _⟩⟩
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, s.fac_left]
  · rw [Category.assoc, pullback.lift_snd]
    exact sq.w.symm

private theorem unit_on_simplex (d : ℕ) (hd : d ≤ n) :
    Function.Bijective (fun a : Δ[d] ⟶ X ↦ a ≫ relativeCoskUnit q n) := by
  have h := (isIso_iff_bijective _).1 (relativeCoskUnit_iso q n d hd)
  constructor
  · intro a b hab
    apply SSet.yonedaEquiv.injective
    apply h.injective
    rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
    exact congrArg SSet.yonedaEquiv hab
  · intro b
    obtain ⟨x, hx⟩ := h.surjective (SSet.yonedaEquiv b)
    refine ⟨SSet.yonedaEquiv.symm x, SSet.yonedaEquiv.injective ?_⟩
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hx

private theorem horn_factor (d : ℕ) (hd : d ≤ n) (i : Fin (d + 2))
    (a : (horn (d + 1) i : SSet.{u}) ⟶ relativeCosk q n) :
    ∃ b, b ≫ relativeCoskUnit q n = a := by
  choose f hf using fun j hj ↦ (unit_on_simplex q n d hd).surjective (horn.ι i j hj ≫ a)
  dsimp only at hf
  have hc : horn.IsCompatible f := by
    cases d with
    | zero => trivial
    | succ d =>
      intro j k hj hk hjk
      apply (unit_on_simplex q n d (by omega)).injective
      dsimp only
      rw [Category.assoc, Category.assoc, hf, hf]
      exact horn.IsCompatible.of_hom a j k hj hk hjk
  refine ⟨hc.desc, horn.hom_ext' fun j hj ↦ ?_⟩
  rw [← Category.assoc, hc.ι_desc]
  exact hf j hj

/-- The relative coskeleton of a Kan fibration is again a Kan fibration. -/
theorem relativeCoskProj_fibration [Fibration q] : Fibration (relativeCoskProj q n) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B i hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨d, ⟨k⟩⟩ := hi
  by_cases hd : d ≤ n
  · constructor
    intro a b sq
    obtain ⟨a', ha⟩ := horn_factor q n d hd k a
    have h : HasLiftingProperty (horn (d + 1) k).ι q :=
      (SSet.modelCategoryQuillen.fibration_iff q).1 inferInstance _
        (SSet.modelCategoryQuillen.horn_ι_mem_J _ _)
    have s : CommSq a' (horn (d + 1) k).ι q b := by
      constructor
      rw [← relativeCoskUnit_proj q n, ← Category.assoc, ha, sq.w]
    exact ⟨⟨s.lift ≫ relativeCoskUnit q n, by rw [← Category.assoc, s.fac_left, ha],
      by rw [Category.assoc, relativeCoskUnit_proj, s.fac_right]⟩⟩
  · apply relativeCoskProj_lifts
    rw [NatTrans.isIso_iff_isIso_app]
    rintro ⟨⟨⟨m⟩, hm⟩⟩
    change m ≤ n at hm
    change IsIso ((horn.{u} (d + 1) k).ι.app (op ⦋m⦌))
    apply (isIso_iff_bijective _).2
    refine ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, ?_⟩, rfl⟩⟩
    rw [horn_obj_eq_univ k m (by omega)]
    exact Set.mem_univ _

/-- The projection has all the boundary lifts strictly above degree `n`. -/
theorem relativeCoskProj_boundaryAbove : (boundaryAbove n).rlp (relativeCoskProj q n) := by
  rw [boundaryAbove_rlp_iff]
  intro d hd
  apply relativeCoskProj_lifts
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨⟨⟨m⟩, hm⟩⟩
  change m ≤ n at hm
  change IsIso ((boundary.{u} d).ι.app (op ⦋m⦌))
  apply (isIso_iff_bijective _).2
  refine ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, ?_⟩, rfl⟩⟩
  rw [boundary_obj_eq_univ m d (by omega)]
  exact Set.mem_univ _

attribute [local instance] kanQuillenModelCategory relativeCoskProj_fibration

/-- The strict fibers are Kan and `(n-1)`-truncated, including the case `n = 0`. -/
theorem relativeCoskProj_truncated [Fibration q] (v : (Δ[0] : SSet.{u}) ⟶ Y) :
    IsHomotopyTruncated ((n : ℤ) - 1) (pullback (relativeCoskProj q n) v) := by
  let p := relativeCoskProj q n
  let : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  let : (pullback p v).KanComplex := isFibrant_of_fibration (pullback.snd p v)
  have hp := (boundaryAbove n).rlp.of_isPullback (IsPullback.of_hasPullback p v)
    (relativeCoskProj_boundaryAbove q n)
  rw [isHomotopyTruncated_iff_exists_simplex_extension]
  intro m hm a
  have h := (boundaryAbove_rlp_iff _ n).1 hp m (by omega)
  have sq : CommSq a (boundary m).ι (pullback.snd p v) (stdSimplex.isTerminalObj₀.from _) :=
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

/-- Apply the reflected mapping test to the concrete relative coskeleton. The
fibration `q` may in particular be a Kan fibration replacement of `f`. -/
theorem relativeCoskProj_slicePrecomp_weak [Fibration q] {A : SSet.{u}}
    [A.KanComplex] [Y.KanComplex] (f : A ⟶ Y)
    (h : HasFinalRelativeTruncation ((n : ℤ) - 1) (spacesEdge f)) :
    simplicialGeometricWeakEquivalences
      (slicePrecomp (relativeCoskProj q n) f (𝟙 Y) f (Category.comp_id f)) :=
  slicePrecomp_weak_of_hasFinalRelativeTruncation_spacesEdge f _ h _
    (relativeCoskProj_truncated q n)

/-! ### Recovering low boundary lifts from the test -/

open MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (toUnit)

private theorem slicePrecomp_fibration {A B T : SSet.{u}} (p : T ⟶ Y) [Fibration p]
    (i : A ⟶ B) [Mono i] (b : B ⟶ Y) (c : A ⟶ Y) (h : i ≫ b = c) :
    Fibration (slicePrecomp p i b c h) := by
  subst c
  let P := Functor.PullbackObjObj.ofHasPullback internalHom i p
  rw [SSet.modelCategoryQuillen.fibration_iff]
  exact SSet.modelCategoryQuillen.J.rlp.of_isPullback (isPullback_slicePrecomp p i b P)
    ((SSet.modelCategoryQuillen.fibration_iff _).1 (SSet.fibration_pullbackObjObjπ P))

/-- If `q` induces a surjection on components of strict maps into `p`, every
map `u` over `Y` extends along a monomorphism after restriction to any part
of `X` lying over its source. Restriction is a fibration, so the extension
can be made strict, not just up to homotopy. -/
theorem exists_extension_of_slicePrecomp_surjective {T A B : SSet.{u}} (p : T ⟶ Y)
    [Fibration p] (u : X ⟶ T) (hu : u ≫ p = q)
    (h : Function.Surjective (mapπ₀ (slicePrecomp p q (𝟙 Y) q (Category.comp_id q))))
    {a : A ⟶ X} {i : A ⟶ B} [Mono i] {b : B ⟶ Y} (sq : CommSq a i q b) :
    ∃ l : B ⟶ T, i ≫ l = a ≫ u ∧ l ≫ p = b := by
  let z := sliceLift p q (homPoint u) (by
    change curry _ ≫ (ihom X).map p = _
    rw [← curry_natural_right, Category.assoc, hu,
      Subsingleton.elim (toUnit (𝟙_ SSet.{u})) (𝟙 _), Category.id_comp])
  let r := slicePrecomp p i b (a ≫ q) sq.w.symm
  let t := slicePrecomp p a q (a ≫ q) rfl
  obtain ⟨s, hs⟩ := h (π₀.mk (SSet.unitHomEquiv _ z))
  have hc : slicePrecomp p b (𝟙 Y) b (Category.comp_id b) ≫ r =
      slicePrecomp p q (𝟙 Y) q (Category.comp_id q) ≫ t := by
    dsimp only [r, t]
    rw [slicePrecomp_comp, slicePrecomp_comp]
    congr 1
    exact sq.w.symm
  have hr : Fibration r := slicePrecomp_fibration p i b _ sq.w.symm
  have hx : mapπ₀ r (mapπ₀ (slicePrecomp p b (𝟙 Y) b (Category.comp_id b)) s) =
      π₀.mk (SSet.unitHomEquiv _ (z ≫ t)) := by
    rw [← mapπ₀_comp_apply, hc, mapπ₀_comp_apply, hs, mapπ₀_mk]
    rfl
  obtain ⟨v, hv⟩ := exists_vertex_of_mapπ₀_eq r _ hx
  let l := (SSet.unitHomEquiv _).symm v
  have hl : l ≫ r = z ≫ t := by
    apply (SSet.unitHomEquiv _).injective
    change r.app _ (SSet.unitHomEquiv _ ((SSet.unitHomEquiv _).symm v)) = _
    rwa [Equiv.apply_symm_apply]
  refine ⟨(ρ_ B).inv ≫ uncurry (l ≫ sliceFst p b), ?_, ?_⟩
  · have he := congrArg (fun f ↦ uncurry (f ≫ sliceFst p (a ≫ q))) hl
    dsimp only [r, t] at he
    rw [Category.assoc, Category.assoc, slicePrecomp_sliceFst, slicePrecomp_sliceFst,
      ← Category.assoc, ← Category.assoc, uncurry_pre_app, uncurry_pre_app,
      show z ≫ sliceFst p q = homPoint u from sliceLift_fst _ _ _ _, homPoint, uncurry_curry] at he
    rw [← Category.assoc, rightUnitor_inv_naturality, Category.assoc, he,
      ← Category.assoc, ← rightUnitor_inv_naturality, Category.assoc, Iso.inv_hom_id_assoc]
  · rw [Category.assoc, uncurry_sliceFst, CartesianMonoidalCategory.rightUnitor_inv_fst_assoc]

/-- A boundary lift for the low-degree unit is determined by the simplex below. -/
theorem relativeCoskUnit_boundary (m : ℕ) (hm : m ≤ n) :
    HasLiftingProperty (boundary m).ι (relativeCoskUnit q n) := by
  constructor
  intro a l sq
  obtain ⟨g, hg⟩ := (unit_on_simplex q n m hm).surjective l
  change g ≫ relativeCoskUnit q n = l at hg
  refine ⟨⟨g, ?_, hg⟩⟩
  cases m with
  | zero => exact boundary.hom_ext₀
  | succ d =>
    apply boundary.hom_ext
    intro j
    apply (unit_on_simplex q n d (by omega)).injective
    dsimp only
    rw [Category.assoc, Category.assoc, Category.assoc, hg, sq.w]

/-- The Kan fibration itself lifts against all boundaries through degree `n`.
Only the single test against its relative coskeleton is needed. -/
theorem hasLiftingProperty_boundary_of_relativeCosk_test [Fibration q]
    (h : simplicialGeometricWeakEquivalences
      (slicePrecomp (relativeCoskProj q n) q (𝟙 Y) q (Category.comp_id q)))
    (m : ℕ) (hm : m ≤ n) : HasLiftingProperty (boundary m).ι q := by
  constructor
  intro a b sq
  obtain ⟨l, hl, hl'⟩ := exists_extension_of_slicePrecomp_surjective q (relativeCoskProj q n)
    (relativeCoskUnit q n) (relativeCoskUnit_proj q n)
    ((isIso_iff_bijective _).1 (simplicialGeometricWeakEquivalences_invertedBy_components _ h)).2 sq
  have := relativeCoskUnit_boundary q n m hm
  let s : CommSq a (boundary m).ι (relativeCoskUnit q n) l := ⟨hl.symm⟩
  refine ⟨⟨s.lift, s.fac_left, ?_⟩⟩
  simpa only [Category.assoc, relativeCoskUnit_proj] using
    (congrArg (· ≫ relativeCoskProj q n) s.fac_right).trans hl'

/-- Final relative truncation of `f` forces low boundary lifting for **any**
Kan fibration replacement `j ≫ q = f` with `j` a geometric weak equivalence. -/
theorem hasLiftingProperty_boundary_of_finalTruncation [Fibration q] [Y.KanComplex]
    {A : SSet.{u}} [A.KanComplex] (f : A ⟶ Y) (j : A ⟶ X)
    (hj : simplicialGeometricWeakEquivalences j) (hf : j ≫ q = f)
    (h : HasFinalRelativeTruncation ((n : ℤ) - 1) (spacesEdge f))
    (m : ℕ) (hm : m ≤ n) : HasLiftingProperty (boundary m).ι q := by
  subst f
  exact hasLiftingProperty_boundary_of_relativeCosk_test q n
    ((slicePrecomp_self_iff_of_fac _ j q hj).2 (relativeCoskProj_slicePrecomp_weak q n _ h)) m hm

end HigherToposTheory.SpacesSliceMapping
