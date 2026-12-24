module

public import HigherToposTheory.Chapter7.LeftAdjointableReflections

/-!
# Left adjointable squares of full subcategories

Consider a square of categories
```
C' --q'--> D'
|          |
p'         p
v          v
C  --q---> D
```
commuting up to isomorphism, in which `p` and `p'` are fully faithful and `q` and `q'` have left
adjoints `qL` and `q'L`. If `qL` maps the objects of `D'` into the essential image of `p'`, then the
square is left adjointable in the sense of
[HTT Definition 7.3.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=768). Nothing has to be
assumed on the relation between `qL` and `q'L`, since `q'L` is determined by `qL`.

* `isLeftAdjointable_of_fullyFaithful_vertical`: the statement for categories.
* `isLeftAdjointableSquare_of_fullyFaithful_vertical`: the statement for ∞-categories.

The case where the horizontal functors `q` and `q'` are fully faithful is treated in
`HigherToposTheory.Chapter7.LeftAdjointableReflections`.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- **Left adjointable squares with fully faithful vertical functors.** Let `η` be a square of
categories in which `p` and `p'` are fully faithful, and `q` and `q'` have left adjoints `qL` and
`q'L`. If `qL (p x)` is isomorphic to an object in the image of `p'` for every `x`, then the square
is left adjointable. -/
theorem isLeftAdjointable_of_fullyFaithful_vertical {C' D' C D : Type*} [Category* C']
    [Category* D'] [Category* C] [Category* D] {p' : C' ⥤ C} {q' : C' ⥤ D'} {p : D' ⥤ D}
    {q : C ⥤ D} [p.Full] [p.Faithful] [p'.Full] [p'.Faithful] {qL : D ⥤ C} {q'L : D' ⥤ C'}
    (adj : qL ⊣ q) (adj' : q'L ⊣ q') (η : q' ⋙ p ≅ p' ⋙ q)
    (h : ∀ x : D', p'.essImage (qL.obj (p.obj x))) : IsLeftAdjointable η := by
  refine ⟨qL, q'L, adj, adj', ?_⟩
  have key (x : D') : IsIso ((pushPullTransform adj adj' η.hom).app x) := by
    let γ : qL.obj (p.obj x) ⟶ p'.obj (q'L.obj x) := (pushPullTransform adj adj' η.hom).app x
    have hγ (c : C') : Function.Bijective fun f : p'.obj (q'L.obj x) ⟶ p'.obj c ↦ γ ≫ f := by
      have e (f : q'L.obj x ⟶ c) : adj.homEquiv _ _ (γ ≫ p'.map f) =
          p.map (adj'.homEquiv _ _ f) ≫ η.hom.app c := by
        have hη := η.hom.naturality f
        dsimp only [Functor.comp_map, Functor.comp_obj] at hη
        rw [Adjunction.homEquiv_naturality_right, adj_homEquiv_pushPullTransform, Category.assoc,
          ← hη, Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]
      have hb : Function.Bijective fun f : q'L.obj x ⟶ c ↦ γ ≫ p'.map f := by
        rw [← (adj.homEquiv _ _).bijective.of_comp_iff']
        have : (adj.homEquiv (p.obj x) (p'.obj c)) ∘ (fun f : q'L.obj x ⟶ c ↦ γ ≫ p'.map f) =
            (fun f ↦ f ≫ η.hom.app c) ∘ p.map ∘ adj'.homEquiv x c := funext e
        rw [this]
        exact ((asIso (η.hom.app c)).homToEquiv).bijective.comp
          ((Functor.FullyFaithful.ofFullyFaithful p).homEquiv.bijective.comp
            (adj'.homEquiv x c).bijective)
      exact (Function.Bijective.of_comp_iff _
        (Functor.FullyFaithful.ofFullyFaithful p').homEquiv.bijective).1 hb
    obtain ⟨c, ⟨i⟩⟩ := h x
    obtain ⟨k, hk⟩ := (hγ c).2 i.inv
    refine ⟨⟨k ≫ i.hom, ?_, ?_⟩⟩
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ i.hom) hk).trans i.inv_hom_id)
    · apply (hγ _).1
      change γ ≫ (k ≫ i.hom) ≫ γ = γ ≫ 𝟙 _
      rw [← Category.assoc, ← Category.assoc, show γ ≫ k = i.inv from hk, i.inv_hom_id,
        Category.id_comp, Category.comp_id]
  exact NatIso.isIso_of_isIso_app _

/-- **Left adjointable squares of ∞-categories with fully faithful vertical functors.** Consider a
square of ∞-categories in which `p` and `p'` are fully faithful, and `q` and `q'` have left adjoints
`qL` and `q'L`. If the composites `p ≫ qL` and `q'L ≫ p'` are homotopic, then the square is left
adjointable. -/
theorem isLeftAdjointableSquare_of_fullyFaithful_vertical {C' D' C D : SSet.{u}}
    [C'.Quasicategory] [D'.Quasicategory] [C.Quasicategory] [D.Quasicategory] {p' : C' ⟶ C}
    {q' : C' ⟶ D'} {p : D' ⟶ D} {q : C ⟶ D} {qL : D ⟶ C} {q'L : D' ⟶ C'}
    (hp : SimplicialMap.IsFullyFaithful p) (hp' : SimplicialMap.IsFullyFaithful p')
    (adj : IsQuasicategoryLeftAdjoint qL q) (adj' : IsQuasicategoryLeftAdjoint q'L q')
    (hθ : AreHomotopic (p ≫ qL) (q'L ≫ p'))
    (η : mapHomotopyCategory q' ⋙ mapHomotopyCategory p ≅
      mapHomotopyCategory p' ⋙ mapHomotopyCategory q) :
    IsLeftAdjointableSquare η := by
  obtain ⟨a⟩ := adj.nonempty_adjunction
  obtain ⟨a'⟩ := adj'.nonempty_adjunction
  obtain ⟨ff⟩ := hp.ordinary
  obtain ⟨ff'⟩ := hp'.ordinary
  have := ff.full
  have := ff.faithful
  have := ff'.full
  have := ff'.faithful
  refine isLeftAdjointable_of_fullyFaithful_vertical a a' η fun x ↦ ?_
  induction x using HomotopyCategory.rec with
  | mk x =>
    obtain ⟨i⟩ := hθ.nonempty_mapHomotopyCategory_iso
    exact ⟨HomotopyCategory.mk (q'L.app (op ⦋0⦌) x), ⟨i.symm.app (HomotopyCategory.mk x)⟩⟩

end HigherToposTheory
