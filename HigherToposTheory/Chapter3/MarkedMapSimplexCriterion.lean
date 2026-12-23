module

public import HigherToposTheory.Chapter3.SharpMappingColimitComparison
public import HigherToposTheory.Chapter3.CartesianEquivalenceClosure
public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.CategoryTheory.Category.ULift

public section

open CategoryTheory Limits MorphismProperty SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {S : SSet.{u}} {L R : SSet.{u} ⥤ MarkedSSetOver S} (a : L ⟶ R)

private abbrev Good (K : SSet.{u}) := IsCartesianEquivalence (a.app K)

private theorem good_of_iso {A B : SSet.{u}} (e : A ≅ B) (h : Good a A) : Good a B := by
  let W := cartesianEquivalences S
  exact W.of_precomp _ _ (isCartesianEquivalence_of_isIso (L.map e.hom))
    ((a.naturality e.hom).symm ▸ W.comp_mem _ _ h (isCartesianEquivalence_of_isIso (R.map e.hom)))

variable [PreservesColimitsOfSize.{u, u} L] [PreservesColimitsOfSize.{u, u} R]
  (hL : ∀ {A B : SSet.{u}} (f : A ⟶ B), Mono f → cofibrationsOver S (L.map f))
  (hR : ∀ {A B : SSet.{u}} (f : A ⟶ B), Mono f → cofibrationsOver S (R.map f))

include hL hR in
private theorem good_of_pushout {A B C D : SSet.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    (p : IsPushout f g i j) (hm : Mono f) (hA : Good a A) (hB : Good a B) (hC : Good a C) :
    Good a D :=
  isCartesianEquivalence_of_markedSlicePushoutComparison (p.map L) (p.map R)
    (hL f hm) (hR f hm) (a.app A) (a.app B) (a.app C) (a.app D)
    (a.naturality f) (a.naturality g) (a.naturality i) (a.naturality j) hA hB hC

private theorem good_of_discreteColimit {J : Type u} {F : Discrete J ⥤ SSet.{u}} {c : Cocone F}
    (h : IsColimit c) (hc : ∀ j, Good a (F.obj j)) : Good a c.pt :=
  isCartesianEquivalence_of_markedSliceDiscreteColimitComparison (Functor.whiskerLeft F a)
    (isColimitOfPreserves L h) (isColimitOfPreserves R h) (a.app c.pt)
    (fun j ↦ a.naturality (c.ι.app j)) hc

include hL hR in
private theorem good_of_natColimit {F : ℕ ⥤ SSet.{u}} {c : Cocone F}
    (h : IsColimit c) (hf : ∀ n : ℕ, Mono (F.map (homOfLE (Nat.le_add_right n 1))))
    (hc : ∀ n, Good a (F.obj n)) : Good a c.pt := by
  let e := ULiftHomULiftCategory.equiv.{u, u} ℕ
  let : PreservesColimitsOfShape ℕ L := preservesColimitsOfShape_of_equiv e.symm L
  let : PreservesColimitsOfShape ℕ R := preservesColimitsOfShape_of_equiv e.symm R
  exact isCartesianEquivalence_of_markedSliceNatColimitComparison (Functor.whiskerLeft F a)
    (isColimitOfPreserves L h) (isColimitOfPreserves R h) (a.app c.pt)
    (fun j ↦ a.naturality (c.ι.app j)) (fun n ↦ hL _ (hf n)) (fun n ↦ hR _ (hf n)) hc

private abbrev emptyInclusion (K : SSet.{u}) : ((⊥ : K.Subcomplex) : SSet.{u}) ⟶ K :=
  (⊥ : K.Subcomplex).ι

open SSet.relativeCellComplexOfMono in
include hL hR in
private theorem good_skeleton (h : ∀ n, Good a (Δ[n] : SSet.{u})) (d : ℕ) (K : SSet.{u}) :
    Good a (skeletonOfMono (emptyInclusion K) d : SSet.{u}) := by
  induction d generalizing K with
  | zero =>
    have hz : skeletonOfMono (emptyInclusion K) 0 = ⊥ :=
      (skeletonOfMono_zero _).trans (Subfunctor.range_ι _)
    let h0 := SSet.Subcomplex.isInitialBot (X := K)
    have : IsIso (a.app ((⊥ : K.Subcomplex) : SSet.{u})) :=
      isIso_of_isInitial (h0.isInitialObj L) (h0.isInitialObj R) _
    exact good_of_iso a (Subcomplex.eqToIso hz.symm) (isCartesianEquivalence_of_isIso _)
  | succ d ih =>
    let D : SSet.{u} := ∂Δ[d]
    let i := emptyInclusion K
    have ht : skeletonOfMono (emptyInclusion D) d = ⊤ := by
      apply (Subcomplex.eq_top_iff_of_hasDimensionLT _ d).2
      intro r hr x _
      rw [skeletonOfMono_obj_eq_top _ hr]
      exact Set.mem_univ _
    have hd : Good a D := good_of_iso a (Subcomplex.eqToIso ht ≪≫ Subcomplex.topIso D) (ih D)
    have hb : Good a (sigmaBoundary i d) :=
      good_of_discreteColimit a (coproductIsCoproduct fun _ : Cell i d ↦ D) (fun _ ↦ hd)
    have hn : Good a (sigmaStdSimplex i d) :=
      good_of_discreteColimit a (coproductIsCoproduct fun _ : Cell i d ↦ (Δ[d] : SSet.{u})) (fun _ ↦ h d)
    exact good_of_pushout a hL hR (isPushout i d).flip
      (inferInstanceAs (Mono (Limits.Sigma.map _))) hb hn (ih K)

include hL hR in
/-- A natural comparison between simplicial-set indexed marked families
whose two functors preserve colimits and send monomorphisms to marked
cofibrations is a Cartesian equivalence if it is one on each standard simplex. -/
theorem isCartesianEquivalence_natTrans_of_stdSimplex
    (h : ∀ n, IsCartesianEquivalence (a.app (Δ[n] : SSet.{u}))) (K : SSet.{u}) :
    IsCartesianEquivalence (a.app K) := by
  let D := relativeCellComplex K
  let c : Cocone D.F := ⟨K, D.incl⟩
  apply good_of_natColimit a hL hR (c := c) D.isColimit
  · intro n
    change Mono (SSet.relativeCellComplexOfMono.r (emptyInclusion K) n)
    exact Subcomplex.mono_homOfLE _
  · exact fun n ↦ good_skeleton a hL hR h n K

end

end HigherToposTheory.MarkedSSet
