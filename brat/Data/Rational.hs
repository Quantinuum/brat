module Data.Rational where

import Prelude hiding (Rational)
import Control.Newtype
import Data.Monoid

data Rational = Integer :/ Integer deriving (Eq, Show)

instance Ord Rational where
  compare (a :/ b) (c :/ d) = compare (a*d) (b*c)

instance Num Rational where
  fromInteger n = n :/ 1
  negate (a :/ b) = negate a :/ b

pattern Infinity :: Rational
pattern Infinity = 1 :/ 0

-- Interpolation "mediant" between two rationals.
-- gives a number greater than the first argument, less than the second.
(><) :: Rational -> Rational -> Rational
(a :/ b) >< (c :/ d) = (a + c) :/ (b + d)

firstRat :: Foldable f => (a -> Rational) -> f a -> Rational
firstRat fn fa = case ala' First foldMap (Just . fn) fa of
  Just r -> r
  Nothing -> Infinity

lastRat :: Foldable f => (a -> Rational) -> f a -> Rational
lastRat fn fa = case ala' Last foldMap (Just . fn) fa of
  Just r -> r
  Nothing -> 0
