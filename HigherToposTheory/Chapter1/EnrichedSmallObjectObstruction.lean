module

public import HigherToposTheory.Chapter1.WeakSaturationMinimality
public import HigherToposTheory.Chapter1.ClosedSelfEnrichment
public import Mathlib.CategoryTheory.Enriched.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Cartesian.InfSemilattice
public import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.Basic
import Mathlib.CategoryTheory.Limits.Preorder
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.Data.Fintype.Order

/-!
# An obstruction to the enriched small-object argument

The unqualified enrichment assertion of [HTT Remark A.1.2.6]
(https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=809) fails for the
self-enrichment of a Boolean square and the singleton bottom-to-top
generator. See Hub #3427.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open scoped CategoryTheory.SemilatticeInf CategoryTheory.MonoidalClosed

namespace HigherToposTheory.EnrichedSmallObjectObstruction

noncomputable section

/-- The four-element Boolean lattice with its preorder category. -/
@[expose] def BooleanSquare := Bool × Bool

instance : CompleteBooleanAlgebra BooleanSquare := inferInstanceAs (CompleteBooleanAlgebra (Bool × Bool))
instance : DecidableEq BooleanSquare := inferInstanceAs (DecidableEq (Bool × Bool))
instance : DecidableLE BooleanSquare := inferInstanceAs (DecidableLE (Bool × Bool))
instance : Fintype BooleanSquare := inferInstanceAs (Fintype (Bool × Bool))
instance : SmallCategory BooleanSquare := Preorder.smallCategory BooleanSquare

instance : MonoidalClosed BooleanSquare where
  closed a :=
    { rightAdj := (show Monotone (fun b : BooleanSquare ↦ a ⇨ b) from
          fun _ _ h ↦ himp_le_himp_left h).functor
      adj := Adjunction.mkOfHomEquiv
        { homEquiv _ _ :=
            { toFun f := homOfLE (le_himp_iff'.2 (leOfHom f))
              invFun f := homOfLE (le_himp_iff'.1 (leOfHom f))
              left_inv _ := Subsingleton.elim _ _
              right_inv _ := Subsingleton.elim _ _ }
          homEquiv_naturality_left_symm _ _ := Subsingleton.elim _ _
          homEquiv_naturality_right _ _ := Subsingleton.elim _ _ } }

private def rightTensorAdjunction (a : BooleanSquare) : tensorRight a ⊣ ihom a :=
  (ihom.adjunction a).ofNatIsoLeft
    (NatIso.ofComponents (fun x ↦ eqToIso (inf_comm a x)) (fun _ ↦ Subsingleton.elim _ _))

/-- The tensor in the actual self-enrichment is meet with the parameter. -/
def tensorComparison (x a : BooleanSquare) : ihom (x ⊓ a) ≅ ihom x ⋙ ihom a :=
  selfEnrichmentTensorIso x a

/-- The cotensor in the actual self-enrichment is implication from the parameter. -/
def cotensorComparison (a x : BooleanSquare) :
    internalHom.flip.obj (a ⇨ x) ≅ internalHom.flip.obj x ⋙ ihom a :=
  selfEnrichmentCotensorIso (rightTensorAdjunction a) x

/-- The monoidal structure on the base preserves small colimits in both variables. -/
theorem tensorPreservesColimits (a : BooleanSquare) :
    PreservesColimitsOfSize.{0, 0} (tensorLeft a) ∧
      PreservesColimitsOfSize.{0, 0} (tensorRight a) :=
  ⟨(ihom.adjunction a).leftAdjoint_preservesColimits,
    (rightTensorAdjunction a).leftAdjoint_preservesColimits⟩

instance : HasColimitsOfSize.{0, 0} BooleanSquare where
  has_colimits_of_shape J := by
    intro _
    constructor
    intro D
    have h := isLUB_sSup (Set.range D.obj)
    exact ⟨⟨Preorder.coconeOfUpperBound D h.1, Preorder.isColimitOfIsLUB D _ h⟩⟩

attribute [local instance] Cardinal.fact_isRegular_aleph0

private theorem colimit_post_bijective (x : BooleanSquare) {J : Type} [SmallCategory J]
    [IsFiltered J] (D : J ⥤ BooleanSquare) :
    Function.Bijective (colimit.post D (uliftCoyoneda.{0}.obj (Opposite.op x))) := by
  classical
  let H := uliftCoyoneda.{0}.obj (Opposite.op x)
  constructor
  · intro a b _
    obtain ⟨j, a', b', ha, hb⟩ :=
      Types.FilteredColimit.jointly_surjective_of_isColimit₂ (colimit.isColimit (D ⋙ H)) a b
    have hab : a' = b' := by
      change ULift.{0} (x ⟶ D.obj j) at a' b'
      exact Subsingleton.elim a' b'
    rw [← ha, ← hb, hab]
  · intro a
    let index (v : BooleanSquare) : J :=
      if h : ∃ j : J, D.obj j = v then h.choose else (IsFiltered.nonempty : Nonempty J).some
    let I := Finset.univ.image index
    let jmax := IsFiltered.sup I ∅
    have hj (j : J) : D.obj j ≤ D.obj jmax := by
      let v := D.obj j
      have hv : D.obj (index v) = v := by
        dsimp [index]
        split
        · exact ‹∃ j : J, D.obj j = v›.choose_spec
        · exact (‹¬ ∃ j : J, D.obj j = v› ⟨j, rfl⟩).elim
      have hmem : index v ∈ I := Finset.mem_image_of_mem index (Finset.mem_univ v)
      have hreach := leOfHom (D.map (IsFiltered.toSup I ∅ hmem))
      simpa only [hv] using hreach
    let c := Preorder.coconeOfUpperBound D (x := D.obj jmax)
      (by rintro _ ⟨j, rfl⟩; exact hj j)
    let g := colimit.desc D c
    refine ⟨colimit.ι (D ⋙ H) jmax (ULift.up (a.down ≫ g)), ?_⟩
    apply ULift.ext
    exact @Subsingleton.elim (x ⟶ colimit D) _ _ _

private theorem compact (x : BooleanSquare) : IsCardinalPresentable x Cardinal.aleph0.{0} := by
  rw [isCardinalPresentable_iff_isCardinalAccessible_uliftCoyoneda_obj.{0}]
  constructor
  intro J _ _
  let := isFiltered_of_isCardinalFiltered J Cardinal.aleph0.{0}
  constructor
  intro D
  let F := uliftCoyoneda.{0}.obj (Opposite.op x)
  let : IsIso (colimit.post D F) := (isIso_iff_bijective _).2 (colimit_post_bijective x D)
  exact preservesColimit_of_isIso_post F D

/-- The actual four-element enrichment base satisfies the ordinary local
presentability hypothesis of the printed small-object argument. -/
theorem isLocallyPresentable : IsLocallyPresentable.{0} BooleanSquare := by
  refine ⟨⟨Cardinal.aleph0, inferInstance, ?_⟩⟩
  apply (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator _ _).2
  refine ⟨⊤, inferInstance, ObjectProperty.isStrongGenerator_iff.2 ⟨?_, ?_⟩, ?_⟩
  · intro X Y f g _
    exact Subsingleton.elim _ _
  · intro X Y i _ hi
    obtain ⟨r, _⟩ := hi Y trivial (𝟙 Y)
    let e : X ≅ Y := ⟨i, r, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    exact e.isIso_hom
  · intro x _
    exact compact x

/-- The usual enrichment by the end of the vertexwise internal Hom objects. -/
noncomputable instance diagramEnrichment (n : ℕ) :
    EnrichedOrdinaryCategory BooleanSquare (Fin n ⥤ BooleanSquare) :=
  Enriched.FunctorCategory.enrichedOrdinaryCategory BooleanSquare BooleanSquare (Fin n)

/-- The original single generator. -/
abbrev generator : (⊥ : BooleanSquare) ⟶ ⊤ := homOfLE bot_le

abbrev generators : MorphismProperty BooleanSquare :=
  MorphismProperty.ofHoms (fun _ : PUnit.{1} ↦ generator)

/-- The diagram of the actual arrow out of bottom ending at the given object. -/
def arrowDiagram (y : BooleanSquare) : Fin 2 ⥤ BooleanSquare :=
  (show Monotone (fun i : Fin 2 ↦ if i = 0 then ⊥ else y) from by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all).functor

@[simp]
theorem arrowDiagram_zero (y : BooleanSquare) : (arrowDiagram y).obj 0 = ⊥ := by
  simp [arrowDiagram]

@[simp]
theorem arrowDiagram_one (y : BooleanSquare) : (arrowDiagram y).obj 1 = y := by
  simp [arrowDiagram]

/-- The endpoints and two original ordinary lifting classes of the output
specified by HTT Proposition A.1.2.5(1). -/
structure IsOriginalFactorization (f : Fin 2 ⥤ BooleanSquare) (d : Fin 3 ⥤ BooleanSquare) : Prop where
  source_eq : d.obj 0 = f.obj 0
  target_eq : d.obj 2 = f.obj 1
  left_mem : weakSaturation.{0} generators (d.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)))
  right_mem : generators.rlp (d.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)))

/-- The printed composite is the original arrow when the two endpoints
are identified. This equality follows from thinness of the example. -/
theorem factorization_composite_eq {f : Fin 2 ⥤ BooleanSquare} {d : Fin 3 ⥤ BooleanSquare}
    (hd : IsOriginalFactorization f d) :
    eqToHom hd.source_eq.symm ≫ d.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫
      d.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) ≫ eqToHom hd.target_eq =
      f.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) :=
  Subsingleton.elim _ _

/-- Every map into a proper element lifts on the right against the actual
generator, because the bottom arrow of a lifting square cannot exist. -/
theorem rlp_of_target_ne_top {a b : BooleanSquare} (f : a ⟶ b) (hb : b ≠ ⊤) :
    generators.rlp f := by
  intro U V i hi
  cases hi
  constructor
  intro u v sq
  exact (hb (top_unique (leOfHom v))).elim

/-- If the target is proper, a candidate first factor lifts against
itself. The diagonal supplies the reverse inequality. -/
theorem forced_middle_proper {b : BooleanSquare} (hb : b ≠ ⊤) {d : Fin 3 ⥤ BooleanSquare}
    (hd : IsOriginalFactorization (arrowDiagram b) d) : d.obj 1 = ⊥ := by
  obtain ⟨h₀, h₂, hleft, _⟩ := hd
  let l := d.map (homOfLE (by decide : (0 : Fin 3) ≤ 1))
  have hProper : d.obj 1 ≠ ⊤ := by
    intro h
    have h₁₂ := leOfHom (d.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)))
    rw [h, h₂, arrowDiagram_one] at h₁₂
    exact hb (top_unique h₁₂)
  have hLift : HasLiftingProperty l l := weakSaturation_le_llp_rlp generators _ hleft _
    (rlp_of_target_ne_top l hProper)
  let sq : CommSq (𝟙 (d.obj 0)) l l (𝟙 (d.obj 1)) := ⟨Subsingleton.elim _ _⟩
  let : sq.HasLift := hLift.sq_hasLift sq
  rw [arrowDiagram_zero] at h₀
  exact bot_unique ((leOfHom sq.lift).trans h₀.le)

/-- Over the top target, lifting against the original generator forces the
middle point to be top. -/
theorem forced_middle_top {d : Fin 3 ⥤ BooleanSquare}
    (hd : IsOriginalFactorization (arrowDiagram ⊤) d) : d.obj 1 = ⊤ := by
  obtain ⟨_, h₂, _, hright⟩ := hd
  let p := d.map (homOfLE (by decide : (1 : Fin 3) ≤ 2))
  have hLift : HasLiftingProperty generator p :=
    hright generator (MorphismProperty.ofHoms.mk PUnit.unit)
  let sq : CommSq (homOfLE bot_le) generator p (homOfLE (by simpa using h₂.ge)) :=
    ⟨Subsingleton.elim _ _⟩
  let : sq.HasLift := hLift.sq_hasLift sq
  exact top_unique (leOfHom sq.lift)

/-- The proper target with first coordinate true and second coordinate false. -/
abbrev split : BooleanSquare := (true, false)

theorem split_ne_top : split ≠ (⊤ : BooleanSquare) := by decide

theorem split_not_le_bot : ¬ split ≤ (⊥ : BooleanSquare) := by decide

/-- Tensoring the generator by the first-coordinate element yields a map
outside the ordinary weak saturation of the singleton generator. -/
theorem tensor_generator_not_weakSaturation :
    ¬ weakSaturation.{0} generators ((tensorLeft split).map generator) := by
  intro h
  let f := (tensorLeft split).map generator
  have hSource : (tensorLeft split).obj (⊥ : BooleanSquare) = ⊥ := inf_bot_eq _
  have hTarget : (tensorLeft split).obj (⊤ : BooleanSquare) = split := inf_top_eq _
  have hb : (tensorLeft split).obj (⊤ : BooleanSquare) ≠ ⊤ := hTarget ▸ split_ne_top
  have hLift : HasLiftingProperty f f := weakSaturation_le_llp_rlp generators _ h _
    (rlp_of_target_ne_top f hb)
  let sq : CommSq (𝟙 _) f f (𝟙 _) := ⟨Subsingleton.elim _ _⟩
  let : sq.HasLift := hLift.sq_hasLift sq
  have hle := leOfHom sq.lift
  rw [hSource, hTarget] at hle
  exact split_not_le_bot hle

/-- The first-coordinate element belongs to the actual enriched Hom from
the top-target arrow to the proper-target arrow. -/
def inputHom :
    split ⟶ (arrowDiagram ⊤ ⟶[BooleanSquare] arrowDiagram split) := by
  change split ⟶ Enriched.FunctorCategory.enrichedHom BooleanSquare
    (arrowDiagram ⊤) (arrowDiagram split)
  refine end_.lift (fun i ↦ ?_) (fun i j f ↦ ?_)
  · change split ⟶ ((arrowDiagram ⊤).obj i ⇨ (arrowDiagram split).obj i)
    apply homOfLE
    fin_cases i
    · simp
    · simp
  · exact Subsingleton.elim _ _

/-- Through the actual middle-object projection, an enriched comparison of
the two forced factorization diagrams would give a forbidden map. -/
theorem no_middle_hom {p q : Fin 3 ⥤ BooleanSquare}
    (hp : IsOriginalFactorization (arrowDiagram split) p)
    (hq : IsOriginalFactorization (arrowDiagram ⊤) q) :
    IsEmpty (split ⟶ (q ⟶[BooleanSquare] p)) := by
  constructor
  intro f
  let middle : split ⟶ (q.obj 1 ⇨ p.obj 1) :=
    f ≫ Enriched.FunctorCategory.enrichedHomπ BooleanSquare q p 1
  have h := leOfHom middle
  rw [forced_middle_top hq, forced_middle_proper split_ne_top hp, top_himp] at h
  exact split_not_le_bot h

/-- HTT Remark A.1.2.6 fails for the actual self-enrichment of the Boolean
square. There is no enriched functor of the specified original
factorizations, even without a preservation requirement on the functor. -/
theorem no_enrichedSmallObjectFactorization :
    ¬ ∃ (T : EnrichedFunctor BooleanSquare (Fin 2 ⥤ BooleanSquare) (Fin 3 ⥤ BooleanSquare)),
      ∀ f, IsOriginalFactorization f (T.obj f) := by
  rintro ⟨T, hT⟩
  let h := no_middle_hom (hT (arrowDiagram split)) (hT (arrowDiagram ⊤))
  exact h.false (inputHom ≫ T.map (arrowDiagram ⊤) (arrowDiagram split))

end

end HigherToposTheory.EnrichedSmallObjectObstruction
